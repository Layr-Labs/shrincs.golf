-- 2026-12-18, Kasimir. Scores on the two opening draws, six
-- paired transitions and terminal guard of the 2753-byte format.
-- Extends CodeWLive and the paired averages with the same visitor
-- record throughout the two moments. The marked groups alone earn
-- rounding-adjusted credit. Original source credits follow by section.
import ShrincsGolfCandidate.Match.CodeWHighBroad
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Recover the exact joint digit thresholds of a
-- paired selection. Trial and priceRows use the paired finite mean law.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
attribute [local instance 10] Classical.propDecidable

variable {e f a b z : ℕ} {r : Bool}

def opened (v : Trial r a b z) (j : ℕ) :=
  ∀ x ∈ sib j, seen (fun i => (v.2.2 i).1.val) x

def level (v : Trial r a b z) (j : ℕ) :=
  if opened v j then cap3 j else
  max (univ.sup (fun i => offered false (v.1 i) j))
      (univ.sup (fun i => offered true (v.2.1 i) j))

theorem level_le (v : Trial r a b z) (j n : ℕ) :
    level v j ≤ n ↔ (opened v j → cap3 j ≤ n) ∧
      (¬opened v j → (∀ i, offered false (v.1 i) j ≤ n) ∧
        ∀ i, offered true (v.2.1 i) j ≤ n) := by
  by_cases h : opened v j <;> simp [level,h,max_le_iff,Finset.sup_le_iff]

theorem bounds (v : Trial r a b z) (j : ℕ) (hj : j < 3) : level v j ≤ cap3 j := by
  rw [level_le]
  exact ⟨fun _ => le_rfl,fun _ => ⟨fun i => offered_cap _ _ j hj,fun i => offered_cap _ _ j hj⟩⟩

theorem covers (v : Trial r a b z) (p : RanksAt f)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    supports e p v ↔ ceilingAt e f p 0 < level v 0 ∧
      ceilingAt e f p 1 < level v 1 ∧ ceilingAt e f p 2 < level v 2 := by
  rw [← unblocked]
  have entry (j : ℕ) (hj : j < 3) :
      ¬blocked e p v j ↔ ceilingAt e f p j < level v j := by
    rw [← not_le,level_le]
    have g : (∀ x ∈ sib j, seen (fun i => (v.2.2 i).1.val) x) = opened v j := rfl
    unfold blocked
    rw [g]
    by_cases h : opened v j <;> simp [h,not_le.mpr (ceiling_bound he hf p j hj)]
  constructor
  · intro h
    exact ⟨(entry 0 (by decide)).mp (h 0 (by decide)),
      (entry 1 (by decide)).mp (h 1 (by decide)),
      (entry 2 (by decide)).mp (h 2 (by decide))⟩
  · intro h j hj
    rw [mem_range] at hj
    rw [entry j hj]
    interval_cases j
    exacts [h.1,h.2.1,h.2.2]

theorem rank_total (v : Trial r a b z) (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    (∑ p : RanksAt f, if supports e p v then 1 else 0) =
      target e f (level v 0) (level v 1) (level v 2) := by
  rw [targetCount he hf (Nat.lt_succ_of_le (bounds v 0 (by decide)))
    (Nat.lt_succ_of_le (bounds v 1 (by decide))) (Nat.lt_succ_of_le (bounds v 2 (by decide)))]
  exact sum_congr rfl fun p _ => if_congr (covers v p he hf) rfl rfl

def face (x y l : ℕ) := (if x < 9 then 1 else 0) + (if y < 9 then 2 else 0) +
  (if l < 7 then 4 else 0)

theorem face_lt (x y l : ℕ) : face x y l < 8 := by unfold face; split_ifs <;> decide

theorem member (x y l j : ℕ) (hj : j < 3) :
    j ∈ depths (face x y l) ↔ bound3 x y l j < cap3 j := by
  interval_cases j <;> unfold face <;> split_ifs <;>
    first | exact iff_of_true (by decide) (by assumption) |
      exact iff_of_false (by decide) (by assumption)

theorem fits (v : Trial r a b z) (x y l : ℕ) :
    trialFits (face x y l) x y l v ↔
      level v 0 ≤ x ∧ level v 1 ≤ y ∧ level v 2 ≤ l := by
  let B := bound3 x y l
  have eq : trialFits (face x y l) x y l v ↔ ∀ j < 3, level v j ≤ B j := by
    constructor
    · rintro ⟨h0,h1,hn⟩ j hj
      rw [level_le]
      exact ⟨fun ho => le_of_not_gt (fun h => hn j ((member x y l j hj).mpr h) ho),
        fun _ => ⟨fun i => h0 i j hj,fun i => h1 i j hj⟩⟩
    · intro h
      have u (j : ℕ) (hj : j < 3) :
          (∀ i, offered false (v.1 i) j ≤ B j) ∧
          (∀ i, offered true (v.2.1 i) j ≤ B j) := by
        have g := (level_le v j (B j)).mp (h j hj)
        by_cases e : opened v j
        · exact ⟨fun i => (offered_cap _ _ j hj).trans (g.1 e),
            fun i => (offered_cap _ _ j hj).trans (g.1 e)⟩
        · exact g.2 e
      refine ⟨fun i j hj => (u j hj).1 i, fun i j hj => (u j hj).2 i, ?_⟩
      intro j hj ho
      have le := mem_range.mp (mem_filter.mp hj).1
      exact (not_lt.mpr (((level_le v j _).mp (h j le)).1 ho)) ((member x y l j le).mp hj)
  rw [eq]
  exact ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩,
    fun h j hj => by interval_cases j; exacts [h.1,h.2.1,h.2.2]⟩

def dist (r : Bool) (a b z x y l : ℕ) :=
  priceRows r a b x y l * guestAt r (face x y l) z

theorem dist_eq (x y l : ℕ) (hx : x < 10) (hy : y < 10) (hl : l < 8)
    (hb : r = false → b = 0) :
    dist r a b z x y l =
      ∑ v : Trial r a b z, if level v 0 ≤ x ∧ level v 1 ≤ y ∧ level v 2 ≤ l
      then (productTag v : ℤ) else 0 := by
  rw [dist,trial_price (face_lt x y l) hx hy hl hb]
  exact sum_congr rfl fun v _ => if_congr (fits v x y l) rfl rfl

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Summation by parts on the three capped dimensions.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

theorem telescope (f : ℕ → ℤ) {u n : ℕ} (h : u ≤ n) (w : ℤ) :
    (∑ i ∈ range (n+1), diff f i n * (if u ≤ i then w else 0)) = f u * w := by
  let g (i : ℕ) := -(f (max i u) * w)
  rw [sum_range_succ]
  have e : (∑ i ∈ range n, diff f i n * (if u ≤ i then w else 0)) =
      ∑ i ∈ range n, (g (i+1) - g i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [diff,if_neg (by omega)]
    by_cases v : u ≤ i
    · simp [v,g,max_eq_left v,max_eq_left (show u ≤ i+1 by omega)]
      <;> ring
    · simp [v,g,max_eq_right (not_le.mp v).le,max_eq_right (show i+1 ≤ u by omega)]
  rw [e,sum_range_sub,diff,if_pos rfl,if_pos h]
  simp [g,max_eq_left h] <;> ring

abbrev Weight := ℕ → ℕ → ℕ → ℤ

def change3 (f : Weight) (x y l : ℕ) :=
  diff (fun k => diff (fun j => diff (fun i => f i j k) x 9) y 9) l 7

theorem recover (f : Weight) {u v w : ℕ} (hu : u ≤ 9) (hv : v ≤ 9) (hw : w ≤ 7) (p : ℤ) :
    (∑ x ∈ range 10, ∑ y ∈ range 10, ∑ l ∈ range 8,
      change3 f x y l * (if u ≤ x ∧ v ≤ y ∧ w ≤ l then p else 0)) = f u v w * p := by
  refine Eq.trans ?_ (telescope (fun i => f i v w) hu p)
  refine sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (telescope (fun j => diff (fun i => f i j w) x 9)
    hv (if u ≤ x then p else 0))
  refine sum_congr rfl fun y _ => ?_
  refine Eq.trans ?_ (telescope (fun k => diff (fun j => diff (fun i => f i j k) x 9) y 9)
    hw (if v ≤ y then if u ≤ x then p else 0 else 0))
  refine sum_congr rfl fun l _ => ?_
  unfold change3
  split_ifs <;> first | rfl | omega

def total (r : Bool) (a b z : ℕ) (f : Weight) :=
  ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ l ∈ range 8,
    change3 f x y l * dist r a b z x y l

variable {a b z e f : ℕ} {r : Bool}

theorem total_eq (g : Weight) (hb : r = false → b = 0) :
    total r a b z g = ∑ v : Trial r a b z,
      g (level v 0) (level v 1) (level v 2) * productTag v := by
  let H (x y l : ℕ) (v : Trial r a b z) := change3 g x y l *
    (if level v 0 ≤ x ∧ level v 1 ≤ y ∧ level v 2 ≤ l then (productTag v : ℤ) else 0)
  have eq : total r a b z g =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ l ∈ range 8, ∑ v, H x y l v := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [dist_eq i j k (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) hb,mul_sum]
  have inner (x : ℕ) : (∑ y ∈ range 10, ∑ l ∈ range 8, ∑ v, H x y l v) =
      ∑ v, ∑ y ∈ range 10, ∑ l ∈ range 8, H x y l v := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  simp only [inner]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => recover g
    (bounds v 0 (by decide)) (bounds v 1 (by decide)) (bounds v 2 (by decide)) _

def scored (r : Bool) (e f a b z : ℕ) (g : ℕ → ℕ → ℕ → Bool) :=
  (total r a b z (fun x y l => if g x y l then (target e f x y l : ℤ) else 0)).toNat

theorem scored_eq (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (g : ℕ → ℕ → ℕ → Bool) :
    scored r e f a b z g = ∑ p : RanksAt f, ∑ v : Trial r a b z,
      if supports e p v ∧ g (level v 0) (level v 1) (level v 2)
      then productTag v else 0 := by
  rw [scored,total_eq _ hb,sum_comm]
  refine Eq.trans ?_ (Int.toNat_natCast _)
  apply congrArg Int.toNat
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← rank_total v he hf]
  cases h : g (level v 0) (level v 1) (level v 2)
  · simp
  · simp only [if_true,and_true,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    split <;> simp

theorem score_count (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (hm : a+b+z ≤ 12) {i : ℕ} (hi : i ≤ a+b+z)
    (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) :
    End.field 176 (scored r e f a b z g) (i+13*j) =
      ∑ p : RanksAt f, ∑ v : Trial r a b z,
        if totalHits (leftHit r) v = i ∧ totalHits (rightHit r) v = j ∧
          supports e p v ∧ g (level v 0) (level v 1) (level v 2) then 1 else 0 := by
  let α := RanksAt f × Trial r a b z
  let x := fun t : α => totalHits (leftHit r) t.2
  let y := fun t : α => totalHits (rightHit r) t.2
  let ok := fun t : α => supports e t.1 t.2 ∧ g (level t.2 0) (level t.2 1) (level t.2 2)
  have hc : Fintype.card α < 2^176 := (card_trial r f a b z).trans_lt
    (denom_bound _ _ _ _ (by omega) hm)
  have ex : scored r e f a b z g = tagged x y (fun t => if ok t then 1 else 0) := by
    rw [scored_eq he hf hb,tagged]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [x,y,ok,product_eq,mul_ite,mul_zero,mul_one]
  rw [ex,recoverTrials x y ok i j _ hi hm (fun t =>
    total_le (leftHit r) (fun u => by unfold leftHit; split <;> omega) t.2) hc,
    Fintype.sum_prod_type]

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Score the shared visitor record before averaging
-- the two target ranks. The exact projection uses the same finite
-- probability decomposition as PairedLaw and PairedFinite.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {a b z e f i j : ℕ} {r : Bool}

def bucket (x y l : ℕ) : Fin 24 :=
  let v := readAt 8 x y l + readAt 9 x y l
  -- Round the base-two score to nearest, breaking exact ties toward even.
  let scores := (List.range 24).filter fun s => Nat.ble (v^5 * 2^(2*s) + s % 2) (2^46)
  ⟨min 23 (scores.length-1),by omega⟩

def markAt (v : Trial r a b z) := bucket (level v 0) (level v 1) (level v 2)
def part (s : Fin 24) (x y l : ℕ) := decide (bucket x y l = s)

def weightAt (r : Bool) (e f a b z i j : ℕ) (s : Fin 24) : ℚ :=
  (End.field 176 (scored r e f a b z (part s)) (i+13*j) : ℚ) /
  (denom r f (a+b+z) (a+b) : ℚ)

def priceAt (e i j : ℕ) (s : Fin 24) (t : SampleAt r f a b z) :=
  if totalHits (leftHit r) t.2 = i ∧ totalHits (rightHit r) t.2 = j ∧
    supports e t.1 t.2 ∧ markAt t.2 = s then (1:ℚ) else 0

theorem price_at (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) (j : ℕ) (s : Fin 24) :
    weightAt r e f a b z i j s = umean (SampleAt r f a b z) (priceAt e i j s) := by
  rw [weightAt,score_count he hf hb hm hi j,umean,card_trial]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp [priceAt,part,markAt]
  have cond_eq (P : Prop) (h k : Decidable P) :
      @ite ℚ P h 1 0 = @ite ℚ P k 1 0 := by
    rw [Subsingleton.elim h k]
  exact cond_eq _ _ _

theorem projected (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (hm : a+b+z ≤ 12) (g : ℕ → ℕ → Fin 24 → ℚ) :
    (∑ i ∈ range (a+b+z+1), ∑ j ∈ range (a+b+z+1-i),
      ∑ s, weightAt r e f a b z i j s * g i j s) =
      umean (SampleAt r f a b z) (fun t => if supports e t.1 t.2 then
        g (totalHits (leftHit r) t.2) (totalHits (rightHit r) t.2) (markAt t.2)
        else 0) := by
  have E : (∑ i ∈ range (a+b+z+1), ∑ j ∈ range (a+b+z+1-i),
      ∑ s, weightAt r e f a b z i j s * g i j s) =
      ∑ i ∈ range (a+b+z+1), ∑ j ∈ range (a+b+z+1-i),
        ∑ s, umean (SampleAt r f a b z) (priceAt e i j s) * g i j s := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    rw [price_at he hf hb hm (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [E]
  simp only [← umean_mul_right,← umean_sum]
  apply umean_congr
  intro t
  let x := totalHits (leftHit r) t.2
  let y := totalHits (rightHit r) t.2
  have h : x+y ≤ a+b+z := total_pair t.2
  rw [sum_eq_single_of_mem x (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem y (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem (markAt t.2) (mem_univ _)]
      · simp [priceAt,x,y,ite_mul]
      · intro s _ hs
        exact mul_eq_zero_of_left (if_neg fun u => hs u.2.2.2.symm) _
    · intro j _ hj
      exact sum_eq_zero fun _ _ => mul_eq_zero_of_left (if_neg fun u => hj u.2.1.symm) _
  · intro i _ hi
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      mul_eq_zero_of_left (if_neg fun u => hi u.1.symm) _

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Project active labels and score after each
-- half of a paired step. Based on the PairedActive conditional law.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q e f : ℕ} {r : Bool}

abbrev Next := ℕ → ℕ → Fin 24 → Pop → ℚ

open Classical in
def draws (k : State q) (o : Fin q → Fin 2) (r : Bool)
    (e f : ℕ) (g : Next) :=
  umean (RanksAt f) fun u => umean (Fin q → Owner r) fun x =>
    let o' := fun i => chooseOrder r (o i) (x i)
    let d := collect k o r x
    if ShrincsGolfCandidate.CodeW.Paired.direct o' r k (fun i => ownerData (x i)) 0 (ceilingAt e f u)
    then g (totalHits (leftHit r) d) (totalHits (rightHit r) d) (markAt d)
      (population (moveChildren k x)) else 0

def runAt (k : State q) (o : Fin q → Fin 2) (r : Bool)
    (e f : ℕ) (g : Next) :=
  let a := Fintype.card (First k o r)
  let b := Fintype.card (Other k o r)
  let z := Fintype.card (Near k)
  let p := population k
  ∑ i ∈ range (a+b+z+1), ∑ j ∈ range (a+b+z+1-i),
    ∑ s, weightAt r e f a b z i j s *
      propagate 2 p (g i j s) (Local.child (p 0+p 1) (i+j) 0)

theorem draws_eq (k : State q) (o : Fin q → Fin 2) (g : Next)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (ha : 0 < population k 0) (hm : population k 0 + population k 1 ≤ 12) :
    draws k o r e f g = runAt k o r e f g := by
  classical
  have count := two_cards k o r
  have near := near_card k
  have hb : r = false → Fintype.card (Other k o r) = 0 := by
    intro hr
    subst r
    exact (front_cards k o).2
  have le : Fintype.card (First k o r) + Fintype.card (Other k o r) +
      Fintype.card (Near k) ≤ 12 := by omega
  simp only [draws,runAt]
  rw [projected he hf hb le]
  conv_rhs => rw [umean_prod]
  apply umean_congr
  intro u
  let G := fun (d : Segment k o r) (y : Pop) =>
    if keep e (u,d) then
      g (totalHits (leftHit r) d) (totalHits (rightHit r) d) (markAt d) y else 0
  have E := background_group k o G
  refine Eq.trans ?_ (E.trans ?_)
  · apply umean_congr
    intro x
    simp only [G,direct_labels (collected k o r x) he hf]
  · rw [← collect_mean k o r]
    apply umean_congr
    intro x
    rw [child_hits k o x]
    have active (d : Segment k o r) : keep e (u,d) ↔ supports e u d :=
      ⟨fun h => h.2, fun h => ⟨by omega,h⟩⟩
    simp only [G,propagate_if,active]
end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. The mark depends on the visitors and selected
-- leaf only. Both rank averages carry exactly the same mark.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
open Pair54.Row.Live.High.Cache.Paired.Face (draws markAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q n e f : ℕ}
attribute [local instance 10] Classical.propDecidable

def markZero (k : State (Fin q)) (o : Fin q → Fin 2) (r : Bool)
    (v : Fin q → Atom) : Fin 24 :=
  if r then markAt (collect k o true (fun i => atomEquiv.symm (v i)))
  else markAt (collect k (fun _ => 0) false ((frontEquiv q).symm (o,v)))

def labelAt (k : State (Fin q)) (o : Fin q → Fin 2) (r : Bool)
    (l : Fin 8) (v : Fin q → Atom) := markZero k o r (rename l _ v)

def marked (n : ℕ) (r : Bool) (e f : ℕ) (o : Fin q → Fin 2)
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :=
  umean (TrialData q f) fun t =>
    if direct o r k t.2.2 t.2.1 (ceilingAt e f t.1)
    then F (labelAt k o r t.2.1 t.2.2) (advance n k ((t.2.1,t.1.1),t.2.2)) else 0

theorem mark_zero (n : ℕ) (r : Bool) (e f : ℕ) (o : Fin q → Fin 2)
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :
    marked n r e f o F k =
      umean (RanksAt f) fun u => umean (Fin q → Atom) fun v =>
        if direct o r k v 0 (ceilingAt e f u)
        then F (markZero k o r v) (advance n k ((0,u.1),v)) else 0 := by
  rw [marked,umean_prod]
  apply umean_congr
  intro u
  rw [umean_prod]
  refine Eq.trans ?_ (umean_const (Fin 8) _)
  apply umean_congr
  intro l
  conv_rhs => rw [← umean_equiv (rename l (Fin q))]
  apply umean_congr
  intro v
  rw [move_direct,move_advance]
  rfl

theorem mark_rear (hn : 2 ≤ n) (k : State (Fin q)) (e f : ℕ)
    (o : Fin q → Fin 2) (g : Fin 24 → Pop → ℚ) :
    marked n true e f o (fun s t => g s (population t)) k =
      draws k o true e f (fun _ _ => g) := by
  rw [mark_zero,draws]
  apply umean_congr
  intro u
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) atomEquiv)]
  apply umean_congr
  intro x
  let v := fun i => ownerData (x i)
  change (if direct o true k v 0 (ceilingAt e f u)
    then g (markZero k o true v) (population (advance n k ((0,u.1),v))) else 0) = _
  have E : advance n k ((0,u.1),v) = moveChildren k x := next_stage n hn k u.1 x
  have H : markZero k o true v = markAt (collect k o true x) := by
    have X : (fun i => atomEquiv.symm (v i)) = x :=
      funext fun i => atomEquiv.symm_apply_apply (x i)
    simp only [markZero,↓reduceIte,X]
  rw [E,H]
  rfl

theorem mark_front (hn : 2 ≤ n) (k : State (Fin q)) (e f : ℕ)
    (g : ℕ → Fin 24 → Pop → ℚ) :
    umean (Fin q → Fin 2) (fun o => marked n false e f o
      (fun s t => g (count8 o t) s (population t)) k) =
    draws k (fun _ => 0) false e f (fun i _ => g i) := by
  simp only [mark_zero]
  rw [swap_mean,draws]
  apply umean_congr
  intro u
  conv_rhs => rw [← umean_equiv (frontEquiv q).symm,umean_prod]
  apply umean_congr
  intro o
  apply umean_congr
  intro v
  let x := (frontEquiv q).symm (o,v)
  have hc : (fun i => chooseOrder false 0 (x i)) = o :=
    funext fun i => Fin.ext (Nat.mod_eq_of_lt (o i).isLt)
  have h := first_hits k (fun _ => 0) x
  rw [hc] at h
  have E : advance n k ((0,u.1),v) = moveChildren k x := next_stage n hn k u.1 x
  rw [E,count8,h,hc]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Apply the visitor-based scores to both halves
-- of each middle pair. A discarded group always has zero discount.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (count8 mark_rear mark_front marked)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def active (p : Pop) := 0 < p 0 ∧ p 0 + p 1 ≤ 7
instance (p : Pop) : Decidable (active p) := by unfold active; infer_instance

abbrev Scores := Fin 24 → Pop → ℚ

def sumAt (p : Pop) (r : Bool) (x e f : ℕ) (g : Next) :=
  let m := p 0 + p 1
  if active p then
    ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i),
      ∑ s, weightAt r e f x (p 0 - x) (p 1) i j s *
        propagate 2 p (g i j s) (Local.child m (i+j) 0)
  else 0

def rear (e f : ℕ) (g : Scores) (x : ℕ) (p : Pop) :=
  -- Count only valid states of the second half.
  if x ≤ p 0 then sumAt p true x (opposite e) (opposite f) (fun _ _ => g) else 0

def front (e f : ℕ) (g : Fin 24 → Scores) (p : Pop) :=
  sumAt p false (p 0) e f (fun i _ s => rear e f (g s) i)

variable {q n e f : ℕ}

theorem keep_eq {r : Bool} (k : State q) (o : Fin q → Fin 2) (g : Next)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    (if active (population k) then draws k o r e f g else 0) =
    sumAt (population k) r (Fintype.card (First k o r)) e f g := by
  have E := two_cards k o r
  have L : population k 0 - Fintype.card (First k o r) = Fintype.card (Other k o r) := by omega
  unfold sumAt
  dsimp only
  split
  next h =>
    rw [draws_eq k o g he hf h.1 (h.2.trans (by decide)),runAt]
    rw [E,near_card,L]
  · rfl

def half (n e f : ℕ) (g : Scores) (o : Fin q → Fin 2) (k : State q) :=
  if active (population k) then
    marked (n+1) true (opposite e) (opposite f) o (fun s t => g s (population t)) k
  else 0

def block (n e f : ℕ) (g : Fin 24 → Scores) (k : State q) :=
  if active (population k) then
    umean (Fin q → Fin 2) fun o =>
      marked n false e f o (fun s => half n e f (g s) o) k
  else 0

theorem half_eq (hn : 2 ≤ n) (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (g : Scores) (o : Fin q → Fin 2) (k : State q) :
    half n e f g o k = rear e f g (count8 o k) (population k) := by
  have hf' : opposite f = 0 ∨ opposite f = 8 ∨ opposite f = 9 := by
    rcases hf with rfl|rfl|rfl <;> decide
  have A : count8 o k ≤ population k 0 := by
    unfold count8
    have := two_cards k o true
    omega
  unfold half
  rw [mark_rear (by omega),rear,if_pos A]
  exact keep_eq k o _ (opposite_ok he) hf'

theorem block_eq (hn : 2 ≤ n) (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (g : Fin 24 → Scores) (k : State q) :
    block n e f g k = front e f g (population k) := by
  let G := fun x s => rear e f (g s) x
  have h (s : Fin 24) (o : Fin q → Fin 2) :
      half n e f (g s) o = (fun t => G (count8 o t) s (population t)) :=
    funext (half_eq hn he hf (g s) o)
  unfold block
  simp only [h]
  rw [mark_front hn k e f G,keep_eq k _ _ he hf,(front_cards k (fun _ => 0)).1]
  rfl

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Apply the 196-bit directed rounding of
-- CodeWLiveRank (PiHiker from matejbester #974) to scored transitions.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {r : Bool} {e f a b z : ℕ}

def asBin (i : ℕ) := Fin.ofNat 24 i

theorem cells_eq (m : ℕ) (g : ℕ → ℕ → Fin 24 → ℚ) :
    (∑ i ∈ cells m, g i.1.1 i.1.2 (asBin i.2)) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), ∑ d, g i j d := by
  rw [cells,sum_product,sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun d => g i j (asBin d))]
  refine sum_congr rfl fun d _ => ?_
  have h : asBin d.val = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  simp only [h]

def rate (r : Bool) (e f a b z : ℕ) (i : Cell) :=
  weightAt r e f a b z i.1.1 i.1.2 (asBin i.2)

theorem rate_nn (r : Bool) (e f a b z : ℕ) (i : Cell) : 0 ≤ rate r e f a b z i := by
  unfold rate weightAt
  positivity

theorem can_pay (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (hm : a+b+z ≤ 12) :
    ∑ i ∈ cells (a+b+z), rate r e f a b z i ≤ 1 := by
  have E := projected he hf hb hm (fun _ _ _ => 1)
  simp only [mul_one] at E
  rw [show (∑ i ∈ cells (a+b+z), rate r e f a b z i) = _ from
    cells_eq _ (weightAt r e f a b z),E,umean]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum
    (g := fun _ => (1:ℚ)) fun _ _ => ?_) (by positivity)) ?_
  · split <;> norm_num
  · simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    by_cases h : (Fintype.card (SampleAt r f a b z) : ℚ) = 0
    · rw [h,div_zero]; exact zero_le_one
    · exact le_of_eq (div_self h)

def localAmount (p : Pop) (g : Next) (i : Cell) :=
  propagate 2 p (g i.1.1 i.1.2 (asBin i.2))
    (Local.child (p 0+p 1) (i.1.1+i.1.2) 0)

def tariff (p : Pop) (r : Bool) (x e f : ℕ) :=
  rate r e f x (p 0-x) (p 1)

theorem read_row {p : Pop} (hp : active p) (x : ℕ) (g : Next) :
    sumAt p r x e f g =
    ∑ i ∈ cells (p 0 + p 1), tariff p r x e f i * localAmount p g i := by
  simp only [sumAt,hp,if_true]
  exact (cells_eq _ (fun i j s =>
    weightAt r e f x (p 0 - x) (p 1) i j s *
      propagate 2 p (g i j s) (Local.child (p 0+p 1) (i+j) 0))).symm

theorem price_row {p : Pop} {x E : ℕ} (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hp : active p) (hx : x ≤ p 0) (hb : r = false → x = p 0)
    (g : Next) (v : Cell → ℕ)
    (up : ∀ i ∈ cells (p 0 + p 1), localAmount p g i ≤ 2^196)
    (ok : ∀ i ∈ cells (p 0 + p 1), bracket (localAmount p g i) (v i) E) :
    bracket (sumAt p r x e f g)
      (roundedDot (cells (p 0 + p 1)) (tariff p r x e f) v) (E + 78*24*2^20 + 1) := by
  have H := hp.2
  have c := can_pay (r := r) (a := x) (b := p 0-x) (z := p 1)
    he hf (fun h => by rw [hb h,Nat.sub_self]) (by omega)
  rw [Nat.add_sub_of_le hx] at c
  rw [read_row hp]
  have z := dot_error _ (tariff p r x e f) _ v E (rate_nn _ _ _ _ _ _) c up ok
  have l := cells_bound (show p 0 + p 1 ≤ 11 by omega)
  exact ⟨z.1,z.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Apply the integral outside and low-class sweeps
-- from CodeWLiveMiddle (PiHiker from matejbester #974) at both half steps.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {p : Pop} {r : Bool} {x e f E j : ℕ}

theorem local_max (p : Pop) (g : Next)
    (up : ∀ i y s u, g i y s u ≤ 2^196) (i : Cell) :
    localAmount p g i ≤ 2^196 := by
  have hi : (2 : Fin 15).val < 14 := by decide
  exact transfer_le hi _ _ _ _ (transfer_le hi _ _ _ _ (up _ _ _)) _

theorem row_max (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hx : x ≤ p 0) (hb : r = false → x = p 0)
    (g : Next) (up : ∀ i y s u, g i y s u ≤ 2^196) :
    sumAt p r x e f g ≤ 2^196 := by
  by_cases hp : active p
  · have H := hp.2
    have c := can_pay (r := r) (a := x) (b := p 0-x) (z := p 1)
      he hf (fun h => by rw [hb h,Nat.sub_self]) (by omega)
    rw [Nat.add_sub_of_le hx] at c
    rw [read_row hp]
    refine le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (local_max p g up i) (rate_nn _ _ _ _ _ _ i)) ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) c
  simp [sumAt,hp]

def readFee (p : Pop) (j : ℕ) (v : ℕ → Flow.Rows) (i : Cell) :=
  if j < i.2 then 0 else
    Radix.sweepAt 7 (i.1.1 + i.1.2) (p 2) (p 3) (j-i.2) (v i.1.1)

def rowNat (p : Pop) (r : Bool) (x e f j : ℕ) (v : ℕ → Flow.Rows) :=
  if active p then
    roundedDot (cells (p 0 + p 1)) (tariff p r x e f) (readFee p j v)
  else 0

theorem price_sweep (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hx : x ≤ p 0) (hb : r = false → x = p 0)
    (g : Next) (v : ℕ → Flow.Rows)
    (up : ∀ i y s u, g i y s u ≤ 2^196)
    (drop : ∀ i y (s : Fin 24), j < s.val → ∀ u, g i y s u = 0)
    (est : ∀ i y (s : Fin 24), s.val ≤ j → ∀ u, load u = load p →
      bracket (g i y s u) (Radix.lookup 7 (j-s.val) (v i) u) E) :
    bracket (sumAt p r x e f g) (rowNat p r x e f j v) (E+p 2+1+78*24*2^20+1) := by
  by_cases hp : active p
  case neg => simp [sumAt,rowNat,hp,bracket] <;> positivity
  rw [rowNat,if_pos hp]
  refine price_row he hf hp hx hb g _ (fun i _ => local_max p g up i) ?_
  intro i h
  have hs : (asBin i.2).val = i.2 := Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp h).2)
  have hc := mem_sigma.mp (mem_product.mp h).1
  have ha := mem_range.mp hc.1
  have hy := mem_range.mp hc.2
  unfold readFee localAmount
  split
  next ht =>
    have eq : g i.1.1 i.1.2 (asBin i.2) = fun _ => (0:ℚ)*0 := funext fun _ => by
      rw [drop _ _ _ (by omega),zero_mul]
    rw [eq,propagate_mul,zero_mul]
    simp [bracket] <;> positivity
  next ht =>
    apply Radix.sweep_error (by decide : 2 ≤ (2:Fin 15).val) (by decide)
    intro u hu
    have hload : load u = load p := by
      rw [hu,load,Fin.sum_univ_four]
      omega
    simpa only [hs] using est i.1.1 i.1.2 (asBin i.2) (by omega) u hload

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Score before drawing target ranks. Apply either
-- moment under the same observations, with both order bits retained.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
open Pair54.Row.Live.High.Cache.Paired.Face (active Scores half block front)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q n e f : ℕ}
attribute [local instance 10] Classical.propDecidable

def reward (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) (z : Seen (Fin q)) :=
  let v := laneE (Fin q) (joinRank z (0,0,0))
  let t := advance n k v.2.1
  if active (population t) then
    g (labelAt k v.1.2 false v.2.1.1.1 v.2.1.2) (labelAt t v.1.2 true v.2.2.1.1 v.2.2.2)
      (population (seenNext n k z))
  else 0

def payment (n p : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) :=
  if active (population k) then
    umean (Seen (Fin q)) fun z => chance middle n k z ^ p * reward n g k z
  else 0

def markedOne (n : ℕ) (r : Bool) (o : Orders (Fin q))
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :=
  umean (Data (Fin q)) fun t =>
    if middle r o k t then F (labelAt k o.2 r t.1.1 t.2) (advance n k t) else 0

def markedTwo (n : ℕ) (r : Bool) (o : Orders₂ (Fin q))
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :=
  umean (Data₂ (Fin q)) fun t =>
    if joint middle r o k t then F (labelAt k o.1.2 r t.1.1.1 t.1.2) (advance₂ n k t) else 0

theorem marked_one (n : ℕ) (r : Bool) (o : Orders (Fin q))
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :
    markedOne n r o F k = marked n r (energy o.1 r) 0 o.2 F k := by
  rw [markedOne,marked,← umean_equiv (oneEquiv q)]
  apply umean_congr
  intro t
  change _ = if direct o.2 r k t.2 t.1.1 (ceilingAt (energy o.1 r) 0 (singleRank t.1.2))
    then F (labelAt k o.2 r t.1.1 t.2) (advance n k t) else 0
  rw [one_rank]
  rfl

theorem marked_two (n : ℕ) (r : Bool) (o : Orders₂ (Fin q))
    (F : Fin 24 → State (Fin q) → ℚ) (k : State (Fin q)) :
    markedTwo n r o F k = marked n r (energy o.1.1 r) (energy o.2 r) o.1.2 F k := by
  rw [markedTwo,marked,← umean_equiv (twoEquiv q o.2 r)]
  apply umean_congr
  intro t
  change _ = if direct o.1.2 r k t.1.2 t.1.1.1
      (ceilingAt (energy o.1.1 r) (energy o.2 r) (doubleRank o.2 r t.1.1.2 t.2))
    then F (labelAt k o.1.2 r t.1.1.1 t.1.2) (advance₂ n k t) else 0
  rw [two_ranks,direct_max]
  rfl

def conditionalMark (n e f : ℕ) (g : Fin 24 → Scores) (o : Fin q → Fin 2) (k : State (Fin q)) :=
  marked n false e f o (fun s => half n e f (g s) o) k

theorem reward_eq₁ (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q))
    (o : Orders (Fin q)) (x y : Data (Fin q)) :
    reward n g k ((expose (Fin q)).symm ((laneE (Fin q)).symm (o,x,y))).1 =
    if active (population (advance n k x)) then
      g (labelAt k o.2 false x.1.1 x.2)
        (labelAt (advance n k x) o.2 true y.1.1 y.2)
        (population (advance (n+1) (advance n k x) y)) else 0 := rfl

theorem first_line (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) :
    umean (Seen (Fin q)) (fun z => chance middle n k z ^ 1 * reward n g k z) =
    umean (Orders (Fin q)) (fun o => conditionalMark n (energy o.1 false) 0 g o.2 k) := by
  let eval := fun a : Family (Fin q) Mid =>
    if paired middle n k a then reward n g k ((expose (Fin q)).symm a).1 else 0
  refine Eq.trans (b := umean (Family (Fin q) Mid) eval) ?_ ?_
  · conv_rhs => rw [← umean_equiv (expose (Fin q)),umean_prod]
    apply umean_congr
    intro z
    rw [pow_one,chance,← umean_mul_right]
    apply umean_congr
    intro t
    simp only [eval,Equiv.symm_apply_apply]
    change _ = if paired middle n k (joinRank z t) then reward n g k z else 0
    split <;> simp
  rw [← umean_equiv (laneE (Fin q)).symm,umean_prod]
  apply umean_congr
  intro o
  rw [conditionalMark,← marked_one n false o,markedOne,umean_prod]
  apply umean_congr
  intro x
  by_cases hx : middle false o k x
  · rw [if_pos hx,half]
    by_cases ha : active (population (advance n k x))
    · rw [if_pos ha,← flip_energy,show opposite 0 = 0 by rfl,← marked_one (n+1) true o,markedOne]
      apply umean_congr
      intro y
      simp only [eval,paired,Equiv.apply_symm_apply,hx,true_and,reward_eq₁,ha,if_true]
    · rw [if_neg ha]
      refine Eq.trans ?_ (umean_const (Data (Fin q)) 0)
      apply umean_congr
      intro y
      unfold eval
      split
      · exact if_neg ha
      · rfl
  · rw [if_neg hx]
    refine Eq.trans ?_ (umean_const (Data (Fin q)) 0)
    apply umean_congr
    intro y
    exact if_neg (fun h => hx h.1)

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Average both rank draws under one score.
-- The two orders in a pair are sampled once for each target.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
open Pair54.Row.Live.High.Cache.Paired.Face (active Scores half block front)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q n e f : ℕ}
attribute [local instance 10] Classical.propDecidable

theorem reward_eq₂ (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q))
    (o : Orders₂ (Fin q)) (x y : Data₂ (Fin q)) :
    reward n g k ((expose₂ (Fin q)).symm (o,x,y)).1 =
    if active (population (advance₂ n k x)) then
      g (labelAt k o.1.2 false x.1.1.1 x.1.2)
        (labelAt (advance₂ n k x) o.1.2 true y.1.1.1 y.1.2)
        (population (advance₂ (n+1) (advance₂ n k x) y)) else 0 := rfl

theorem second_line (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) :
    umean (Seen (Fin q)) (fun z => chance middle n k z ^ 2 * reward n g k z) =
    umean (Orders₂ (Fin q)) (fun o =>
      conditionalMark n (energy o.1.1 false) (energy o.2 false) g o.1.2 k) := by
  let eval := fun p : Seen (Fin q) × Target × Target =>
    if paired middle n k (joinRank p.1 p.2.1) ∧ paired middle n k (joinRank p.1 p.2.2)
    then reward n g k p.1 else 0
  refine Eq.trans (b := umean (Seen (Fin q) × Target × Target) eval) ?_ ?_
  · conv_rhs => rw [umean_prod]
    apply umean_congr
    intro z
    rw [sq,chance,← umean_prod_mul,← umean_mul_right]
    apply umean_congr
    intro t
    unfold eval
    split_ifs <;> simp_all
  rw [← umean_equiv (expose₂ (Fin q)).symm,umean_prod]
  apply umean_congr
  intro o
  rw [conditionalMark,← marked_two n false o,markedTwo,umean_prod]
  apply umean_congr
  intro x
  by_cases hx : joint middle false o k x
  · rw [if_pos hx,half]
    by_cases ha : active (population (advance₂ n k x))
    · rw [if_pos ha,← flip_energy,← flip_energy,← marked_two (n+1) true o,markedTwo]
      apply umean_congr
      intro y
      unfold eval
      exact if_congr ((square_split middle n k o x y).trans (and_iff_right hx)) ((reward_eq₂ n g k o x y).trans (if_pos ha)) rfl
    · rw [if_neg ha]
      refine Eq.trans ?_ (umean_const (Data₂ (Fin q)) 0)
      apply umean_congr
      intro y
      unfold eval
      rw [reward_eq₂,if_neg ha,ite_self]
  · rw [if_neg hx]
    refine Eq.trans ?_ (umean_const (Data₂ (Fin q)) 0)
    apply umean_congr
    intro y
    exact if_neg fun h => hx ((square_split middle n k o x y).mp h).1

theorem first_bill (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) :
    payment n 1 g k = (block n 8 0 g k + block n 9 0 g k) / 2 := by
  unfold payment Face.block
  split
  next =>
    rw [first_line,umean_prod]
    rw [umean,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat]
    rfl
  · norm_num

theorem second_bill (n : ℕ) (g : Fin 24 → Scores) (k : State (Fin q)) :
    payment n 2 g k =
      ((block n 8 8 g k + block n 8 9 g k) +
       (block n 9 8 g k + block n 9 9 g k)) / 4 := by
  unfold payment Face.block
  split
  next =>
    rw [second_line,← umean_equiv (orderEquiv q).symm,umean_prod]
    rw [umean,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,
      Fintype.card_prod,Fintype.card_fin]
    rw [show ((2*2 : ℕ) : ℚ) = 4 by norm_num]
    rfl
  · norm_num

def blockTotal (p : ℕ) (g : Fin 24 → Scores) (t : Pop) :=
  if p = 1 then (front 8 0 g t + front 9 0 g t) / 2 else
    ((front 8 8 g t + front 8 9 g t) + (front 9 8 g t + front 9 9 g t)) / 4

theorem total_eq (hn : 2 ≤ n) {p : ℕ} (hp : p = 1 ∨ p = 2)
    (g : Fin 24 → Scores) (k : State (Fin q)) :
    payment n p g k = blockTotal p g (population k) := by
  have B {e f : ℕ} (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
      block n e f g k = front e f g (population k) := Face.block_eq hn he hf g k
  rcases hp with rfl|rfl
  · rw [first_bill,blockTotal,if_pos rfl,B (.inl rfl) (.inl rfl),B (.inr rfl) (.inl rfl)]
  · rw [second_bill,blockTotal,if_neg (by decide : (2:ℕ) ≠ 1),
      B (.inl rfl) (.inr (.inl rfl)),B (.inl rfl) (.inr (.inr rfl)),
      B (.inr rfl) (.inr (.inl rfl)),B (.inr rfl) (.inr (.inr rfl))]

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Accumulate all six scores on the visitor
-- product, conditioning the next pair on the current state.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired.Face (active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q p n : ℕ}

def shift (n : ℕ) (k : State (Fin q)) (z : Seen (Fin q)) :=
  let v := laneE (Fin q) (joinRank z (0,0,0))
  let t := advance n k v.2.1
  if active (population t) then
    some ((labelAt k v.1.2 false v.2.1.1.1 v.2.1.2).val +
      (labelAt t v.1.2 true v.2.2.1.1 v.2.2.2).val)
  else none

def histogram (p : ℕ) (F : ℕ → Pop → ℚ) : ℕ → ℕ → Pop → ℚ
  | 0 => F
  | d+1 => fun i => blockTotal p fun s t => histogram p F d (i+(s.val+t.val))

def scanMark (q : ℕ) :
    (d : ℕ) → (Fin d → ℕ) → (Fin d → Seen (Fin q)) → State (Fin q) → ℕ →
      Option (ℕ × State (Fin q))
  | 0,_,_,k,i => some (i,k)
  | d+1,R,z,k,i =>
    if active (population k) then
      (shift (R 0) k (z 0)).bind fun j =>
        scanMark q d (fun m => R m.succ) (fun m => z m.succ)
          (seenNext (R 0) k (z 0)) (i+j)
    else none

def atEnd (F : ℕ → Pop → ℚ) : Option (ℕ × State (Fin q)) → ℚ
  | none => 0
  | some (i,k) => F i (population k)

theorem reward_eq_shift (n : ℕ) (k : State (Fin q)) (z : Seen (Fin q))
    (i : ℕ) (F : ℕ → Pop → ℚ) :
    reward n (fun s t => F (i+(s.val+t.val))) k z =
      match shift n k z with
      | some j => F (i+j) (population (seenNext n k z))
      | none => 0 := by
  simp only [reward,shift]
  split <;> rfl

theorem histogram_eq (hp : p = 1 ∨ p = 2) (F : ℕ → Pop → ℚ) :
    ∀ d (R : Fin d → ℕ), (∀ j, 2 ≤ R j) → ∀ (k : State (Fin q)) (i : ℕ),
      umean (Fin d → Seen (Fin q)) (fun z =>
        pathProduct p (fun _ => 1) d (fun _ => middle) R z k * atEnd F (scanMark q d R z k i)) =
      histogram p F d i (population k)
  | 0,_,_,k,i => by
    simpa only [pathProduct,scanMark,histogram,atEnd,one_mul] using
      (umean_const (Fin 0 → Seen (Fin q)) (F i (population k)))
  | d+1, R, hR, k, i => by
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Seen (Fin q))),umean_prod,
      histogram]
    conv_rhs => dsimp only
    rw [← total_eq (hR 0) hp,payment]
    by_cases h : active (population k)
    · rw [if_pos h]
      apply umean_congr
      intro x
      simp only [pathProduct,scanMark,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
        h,if_true,mul_assoc]
      rw [umean_mul_left,reward_eq_shift (R 0) k x i (histogram p F d)]
      cases shift (R 0) k x with
      | none => simp [atEnd,umean_const]
      | some j =>
        simp only [Option.bind]
        rw [histogram_eq hp F d (fun j => R j.succ) (fun j => hR j.succ)]
    · simp [scanMark,h,atEnd,umean_const]

def suffix (q : ℕ) (k : State (Fin q)) (z : Fin 6 → Seen (Fin q)) :=
  scanMark q 6 start z k 0

theorem suffix_eq (hp : p = 1 ∨ p = 2) (F : ℕ → Pop → ℚ) (k : State (Fin q)) :
    umean (Fin 6 → Seen (Fin q)) (fun z =>
      pathProduct p (fun _ => 1) 6 (fun _ => middle) start z k * atEnd F (suffix q k z)) =
    histogram p F 6 0 (population k) :=
  histogram_eq hp F 6 start (fun i => by unfold start; omega) k 0

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Apply the clipping bound using a score
-- measurable from the shared paired draws. No independence of scores
-- and visitor counts is assumed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

theorem clip_pay {x r : ℚ} (hx : 0 ≤ x) (hr : 0 ≤ r) (t : ℚ) :
    PathClip.charge t x ≤ (1-r)^2 * x^2 + 2*t*r*x := by
  unfold PathClip.charge
  have v : x-t ≤ PathClip.high t x := le_max_left _ _
  have g := mul_le_mul_of_nonneg_left v (mul_nonneg hr hx)
  linarith only [g,sq_nonneg (PathClip.high t x - r*x)]

variable {q U m : ℕ} [NeZero U]

theorem budget (U q : ℕ) [NeZero U] (hu : Pair54.Lane.Route U) (t : ℚ)
    (r : World U q → ℚ) (hr : ∀ i, 0 ≤ r i) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) p)) ≤
    umean (World U q) (fun w => (1-r w)^2 * score 2 w + 2*t*r w * score 1 w) := by
  have h : 64/U*U=64 := by rcases hu with rfl|rfl|rfl <;> decide
  rw [← umean_equiv (lay U q), umean_prod]
  apply umean_mono
  intro H
  rw [← umean_equiv (takePath U).symm]
  apply umean_mono
  rintro ⟨b,l⟩
  let P := fun x => View.Route.coveredD U (Set.range H)
    (View.ofPath ((takePath U).symm (b,l)) x)
  let w := lay U q (H,b,l)
  have he (x : View.Ranks) : P x ↔ rankTest U (tag b.val) (beginAt b (fun i => (H i).u))
      (record (make 0 l default) H) x := by
    unfold P
    rw [take_make, Equiv.apply_symm_apply]
    exact hand h hu b l H x
  have hx : 0 ≤ mass P := by
    unfold mass umean
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  have eq (k) : mass P ^ k = score k w :=
    (congrArg (· ^ k) (mass_congr he)).trans (charge_eq _ _ _ _ _)
  have e := eq 1
  rw [pow_one] at e
  change PathClip.charge t (mass P) ≤ (1-r w)^2 * score 2 w + 2*t*r w * score 1 w
  rw [← eq 2,← e]
  exact clip_pay hx (hr _) t

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def component (s : World U q → ι) (k : ℕ) (j : ι) :=
  umean (World U q) (fun w => if s w = j then score k w else 0)

theorem weighted (s : World U q → ι) (a : ι → ℚ) (k : ℕ) :
    umean (World U q) (fun w => a (s w) * score k w) =
    ∑ j, a j * component s k j := by
  unfold component
  simp only [← umean_mul_left]
  rw [← umean_sum]
  apply umean_congr
  intro w
  simp [mul_ite]

theorem score_bound (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    (s : World U q → ι) (r : ι → ℚ) (hr : ∀ j, 0 ≤ r j)
    (u v : ι → ℚ) (d : ∀ j, component s 1 j ≤ u j) (e : ∀ j, component s 2 j ≤ v j) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) p)) ≤
    ∑ j, ((1-r j)^2*v j + 2*t*r j*u j) := by
  refine le_trans (budget U q hu t (fun w => r (s w)) (fun w => hr _)) ?_
  rw [umean_add,weighted s (fun j => (1-r j)^2) 2,
    weighted s (fun j => 2*t*r j) 1,← sum_add_distrib]
  exact sum_le_sum fun j _ => add_le_add (mul_le_mul_of_nonneg_left (e j) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (d j) (mul_nonneg (by positivity) (hr j)))
/-- The scored part may be a strict subset of the support. Use zero
discount on the omitted bin, leaving that contribution at its raw cost. -/
theorem scored_discount (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    (s : World U q → ι) (r : ι → ℚ) (hr : ∀ j, 0 ≤ r j) (rr : ∀ j, r j ≤ 1)
    (u v : ι → ℚ) (d : ∀ j, component s 1 j ≤ u j) (e : ∀ j, v j ≤ component s 2 j) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) p)) ≤
    Live.High.Cache.Paired.pairedMean U q 2 -
      ∑ j, ((2-r j)*r j*v j - 2*t*r j*u j) := by
  refine le_trans (budget U q hu t (fun w => r (s w)) (fun w => hr _)) ?_
  have h := (score_eq (m := 64 / U) (by rcases hu with rfl|rfl|rfl <;> decide)
    hu q 2).symm.trans (path_moments hu q 2 (.inr rfl))
  have hs : (∑ j, component s 2 j) = Live.High.Cache.Paired.pairedMean U q 2 := by
    simpa using ((weighted s (fun _ => 1) 2).symm.trans
      (show umean (World U q) (fun w => (1:ℚ)*score 2 w) =
        Live.High.Cache.Paired.pairedMean U q 2 by simp only [one_mul]; exact h))
  rw [umean_add,weighted s (fun j => (1-r j)^2) 2,
    weighted s (fun j => 2*t*r j) 1,← sum_add_distrib,← hs,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have l := mul_le_mul_of_nonneg_left (e j)
    (mul_nonneg (show 0 ≤ 2-r j by linarith [rr j]) (hr j))
  have h1 := mul_le_mul_of_nonneg_left (d j) (mul_nonneg (show 0 ≤ 2*t by positivity) (hr j))
  linarith only [l,h1]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Numeric credit from a pair of finite score histograms.
-- Both moments must use the same score. Omitted events have zero credit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def credit (p d m v : ℕ) := (v*d - p*m)^2 / (d^2 * v)

theorem credit_le {p d m v : ℕ} (hd : 0 < d) {t : ℚ} (ht : t ≤ (p:ℚ)/d)
    {c : ℚ} (hc : 0 < c) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧
      (credit p d m v : ℚ) / c ≤ (2-r)*r*((v:ℚ)/c) - 2*t*r*((m:ℚ)/c) := by
  by_cases h : v*d ≤ p*m
  · exact ⟨0,le_rfl,by norm_num,by simp [credit,Nat.sub_eq_zero_of_le h]⟩
  have hd' : 0 < (d:ℚ) := by positivity
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h0; simp [h0] at h)
  have hv' : 0 < (v:ℚ) := by positivity
  have h1 : (p:ℚ)*m ≤ (v:ℚ)*d := by exact_mod_cast (le_of_not_ge h)
  let r := ((v:ℚ)*d-p*m)/(v*d)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h1) (by positivity)
  have hu : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < (v:ℚ)*d)).mpr (by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) p) (Nat.cast_nonneg m)])
  refine ⟨r, hr, hu, ?_⟩
  have hn : (credit p d m v : ℚ) * ((d:ℚ)^2*v) ≤ ((v:ℚ)*d-p*m)^2 := by
    have cp : (credit p d m v : ℚ) * (↑(d^2*v : ℕ)) ≤
        (↑((v*d - p*m)^2 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_mul_le_self ((v*d-p*m)^2) (d^2*v))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub (le_of_not_ge h),
      Nat.cast_mul,Nat.cast_mul] at cp
    exact cp
  have le : (credit p d m v : ℚ) ≤ ((v:ℚ)*d-p*m)^2 / (d^2*v) :=
    (le_div_iff₀ (by positivity)).mpr hn
  calc
    _ ≤ (((v:ℚ)*d-p*m)^2 / (d^2*v)) / c := div_le_div_of_nonneg_right le hc.le
    _ = (2-r)*r*((v:ℚ)/c) - 2*((p:ℚ)/d)*r*((m:ℚ)/c) := by
      dsimp [r]
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hr)
      (by positivity)) _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U q : ℕ} [NeZero U]

theorem deduct (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    {c : ℚ} (hc : 0 < c)
    (s : World U q → ι) (m v : ι → ℕ)
    (hu1 : ∀ i, component s 1 i ≤ (m i : ℚ)/c) (hu2 : ∀ i, (v i : ℚ)/c ≤ component s 2 i) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun y =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) y)) ≤
      Live.High.Cache.Paired.pairedMean U q 2 -
      (↑(∑ j, credit p d (m j) (v j)) : ℚ)/c := by
  choose r hr r1 z using fun i => credit_le (v := v i) (m := m i) hd hp hc
  refine le_trans (scored_discount hu ht s r hr r1 _ _ hu1 hu2) ?_
  apply sub_le_sub_left
  rw [Nat.cast_sum,sum_div]
  exact sum_le_sum fun i _ => z i

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Append the unchanged terminal guard to
-- the marked middle sequence. Discarded paths receive zero credit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live (population Pop)
open Live.High.Cache.Paired.Face (active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q k U : ℕ}

theorem applied (k : ℕ) (g : State (Fin q) → ℚ) (d : ℕ)
    (R : Fin d → ℕ) (z : Fin d → Seen (Fin q)) (v : State (Fin q)) (i : ℕ)
    (j : ℕ) (t : State (Fin q)) (h : scanMark q d R z v i = some (j,t)) :
    pathProduct k g d (fun _ => middle) R z v =
      pathProduct k (fun _ => 1) d (fun _ => middle) R z v * g t := by
  induction d generalizing i v with
  | zero =>
    simp only [scanMark,Option.some.injEq,Prod.mk.injEq] at h
    simp [pathProduct,h.2]
  | succ d ih =>
    rw [scanMark] at h
    split at h
    next =>
      cases h' : shift (R 0) v (z 0) with
      | none => rw [h'] at h; contradiction
      | some x =>
        rw [h'] at h
        simp only [Option.bind] at h
        simp only [pathProduct,mul_assoc]
        exact congrArg (_ * ·) (ih _ _ _ _ h)
    · contradiction

def guardLabel (U : ℕ) (s : Bool) (x : Fin q → Stop)
    (t : Option (ℕ × State (Fin q))) : Option ℕ :=
  t.bind fun z =>
    if active (population z.2) then
      some (z.1 + Live.fine 14 (population z.2) (Live.portion U s 14 z.2 (drawLast x)))
    else none

def finalAt (U q k : ℕ) (s : Bool) (F : ℕ → ℚ) (i : ℕ) (p : Pop) :=
  if active p then
    Live.suffix U q s k Live.fine (fun _ : Fin 1 => 14) (fun j => F (i+j)) p
  else 0

def useAt (F : ℕ → ℚ) : Option ℕ → ℚ
  | none => 0
  | some i => F i

theorem guard_law (U k : ℕ) (s : Bool) (F : ℕ → ℚ) (i : ℕ) (v : State (Fin q)) :
    umean (Fin q → Stop) (fun x =>
      Live.portion U s 14 v (drawLast x) ^ k * useAt F (guardLabel U s x (some (i,v)))) =
    finalAt U q k s F i (population v) := by
  by_cases h : active (population v)
  · simp only [guardLabel,Option.bind,h,if_true,useAt,finalAt,Live.last_law,
      Live.last_portion,drawLast]
    rfl
  · simp [guardLabel,h,useAt,finalAt,umean_const]

theorem tail_charge (U k : ℕ) (s : Bool) (F : ℕ → ℚ) (v : State (Fin q))
    (z : Fin 6 → Seen (Fin q)) :
    umean (Fin q → Stop) (fun x => pathProduct k
      (fun t => Live.portion U s 14 t (drawLast x) ^ k)
      6 (fun _ => middle) start z v * useAt F (guardLabel U s x (suffix q v z))) =
    pathProduct k (fun _ => 1) 6 (fun _ => middle) start z v *
      atEnd (finalAt U q k s F) (suffix q v z) := by
  cases h : suffix q v z with
  | none => simp [guardLabel,useAt,atEnd,umean_const]
  | some a =>
    obtain ⟨i,t⟩ := a
    rw [atEnd,← guard_law,← umean_mul_left]
    apply umean_congr
    intro x
    rw [applied k _ 6 start z v 0 i t h,mul_assoc]

theorem full_charge (U : ℕ) (hk : k = 1 ∨ k = 2) (s : Bool)
    (F : ℕ → ℚ) (v : State (Fin q)) :
    umean (Fin 6 → Seen (Fin q)) (fun z =>
      umean (Fin q → Stop) (fun x => pathProduct k
        (fun t => Live.portion U s 14 t (drawLast x) ^ k)
        6 (fun _ => middle) start z v * useAt F (guardLabel U s x (suffix q v z)))) =
    histogram k (finalAt U q k s F) 6 0 (population v) := by
  rw [← suffix_eq hk]
  exact umean_congr (tail_charge U k s F v)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Only offsets up to the requested bucket
-- contribute to the weighted price. Each row has mass at most one.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (blockTotal histogram)
open ShrincsGolfCandidate.CodeW.Paired.Line (finalAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {p : Pop} {r : Bool} {x e f U q k j : ℕ}

theorem rear_max (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (g : Scores) (up : ∀ s u, g s u ≤ 2^196) : rear e f g x p ≤ 2^196 := by
  rw [rear]
  split
  next h =>
    have hf' : opposite f = 0 ∨ opposite f = 8 ∨ opposite f = 9 := by
      rcases hf with rfl|rfl|rfl <;> decide
    exact row_max (opposite_ok he) hf' h (by simp) _ (fun _ _ => up)
  next => norm_num

theorem front_max (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (g : Fin 24 → Scores) (up : ∀ t s u, g t s u ≤ 2^196) : front e f g p ≤ 2^196 := by
  unfold front
  exact row_max he hf le_rfl (fun _ => rfl) _ fun _ _ t _ => rear_max he hf _ (up t)

theorem block_max (k : ℕ) (g : Fin 24 → Scores) (up : ∀ t s u, g t s u ≤ 2^196) :
    blockTotal k g p ≤ 2^196 := by
  have B {a b : ℕ} (ha : a = 8 ∨ a = 9) (hb : b = 0 ∨ b = 8 ∨ b = 9) :=
    front_max (p := p) ha hb g up
  rw [blockTotal]
  split
  · linarith only [B (.inl rfl) (.inl rfl),B (.inr rfl) (.inl rfl)]
  · linarith only [B (.inl rfl) (.inr (.inl rfl)), B (.inl rfl) (.inr (.inr rfl)),
       B (.inr rfl) (.inr (.inl rfl)), B (.inr rfl) (.inr (.inr rfl))]

theorem row_nil (g : Next) (hg : ∀ i y s u, g i y s u = 0) : sumAt p r x e f g = 0 := by
  by_cases hp : active p
  · rw [read_row hp]
    refine sum_eq_zero fun i _ => ?_
    have eq : g i.1.1 i.1.2 (asBin i.2) = fun _ => (0:ℚ)*0 := funext fun _ => by
      rw [hg,zero_mul]
    rw [localAmount,eq,propagate_mul,zero_mul,mul_zero]
  · simp [sumAt,hp]

theorem rear_nil (g : Scores) (hg : ∀ s u, g s u = 0) : rear e f g x p = 0 := by
  rw [rear]
  split
  next => exact row_nil _ (fun _ _ => hg)
  next => rfl

theorem block_nil (k : ℕ) (g : Fin 24 → Scores) (hg : ∀ t s u, g t s u = 0) :
    blockTotal k g p = 0 := by
  have B (a b : ℕ) : front a b g p = 0 :=
    row_nil _ fun _ _ t _ => rear_nil _ (hg t)
  simp [blockTotal,B]

def exactBin (U q k j : ℕ) (s : Bool) :=
  histogram k (finalAt U q k s (test j))

theorem exact_max (s : Bool) (d i : ℕ) (u : Pop) :
    exactBin U q k j s d i u ≤ 2^196 := by
  unfold exactBin
  induction d generalizing i u with
  | zero =>
    rw [histogram,finalAt]
    split
    next =>
      exact (chain_bounds U s k (byPop fine) 1 (fun _ => 14) (representative q u)
        (fun n => test j (i+n)) (2^196) (fun _ => by unfold test; split <;> norm_num)).2
    next => norm_num
  | succ d ih =>
    rw [histogram]
    exact block_max _ _ fun _ _ _ => ih _ _

theorem exact_nil (s : Bool) (d i : ℕ) (hi : j < i) (u : Pop) :
    exactBin U q k j s d i u = 0 := by
  unfold exactBin
  induction d generalizing i u with
  | zero =>
    rw [histogram,finalAt]
    split
    next =>
      have z := chain_bounds U s k (byPop fine) 1 (fun _ => 14) (representative q u)
        (fun n => test j (i+n)) 0 (fun n => by simp [test,show i+n ≠ j by omega])
      exact le_antisymm z.2 z.1
    next => rfl
  | succ d ih =>
    rw [histogram]
    exact block_nil _ _ fun _ _ _ => ih _ (by omega) _

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. One paired sweep rounds the two halves in
-- reverse order, keeping the count of visitors to the first book.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def fitsBin (q j : ℕ) (g : ℕ → Pop → ℚ) (v : Flow.Rows) (E : ℕ) :=
  ∀ i ≤ j, ∀ p, load p = q → bracket (g i p) (Radix.lookup 7 (j-i) v p) E

def more (q E : ℕ) := E+q+1+78*24*2^20+1

def nextFee (p : Pop) (e f x j : ℕ) (v : Flow.Rows) :=
  if x ≤ p 0 then rowNat p true x (opposite e) (opposite f) j (fun _ => v) else 0

def rearBin (e f x : ℕ) (g : ℕ → Pop → ℚ) (i : ℕ) :=
  rear e f (fun t => g (i+t.val)) x

variable {p : Pop} {e f x q E j : ℕ} {v : Flow.Rows} {g : ℕ → Pop → ℚ}

theorem extend_le (hp : load p = q) :
    E+p 2+1+78*24*2^20+1 ≤ more q E := by
  rw [load,Fin.sum_univ_four] at hp
  unfold more
  omega

theorem rear_est (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hp : load p = q) (up : ∀ i u, g i u ≤ 2^196)
    (drop : ∀ i, j < i → ∀ u, g i u = 0) (est : fitsBin q j g v E)
    {i : ℕ} (hi : i ≤ j) :
    bracket (rearBin e f x g i p) (nextFee p e f x (j-i) v) (more q E) := by
  rw [rearBin,rear,nextFee]
  split
  next h =>
    have hf' : opposite f = 0 ∨ opposite f = 8 ∨ opposite f = 9 := by
      rcases hf with rfl|rfl|rfl <;> decide
    have H := price_sweep (p := p) (r := true) (E := E) (j := j-i) (opposite_ok he)
      hf' h (by simp) (fun _ _ t => g (i+t.val)) (fun _ => v)
      (fun _ _ _ => up _) (fun _ _ t ht => drop _ (by omega))
      (fun _ _ t ht u hu => by
        rw [Nat.sub_sub]
        exact est _ (by omega) u (hu.trans hp))
    exact ⟨H.1,H.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (extend_le hp)))⟩
  next => simp [bracket,more] <;> positivity

def Saves (q e f : ℕ) (v : Flow.Rows) (rows : ℕ → Flow.Rows) :=
  ∀ x, ∀ t < 79, ∀ u, load u = q →
    Radix.lookup 7 t (rows x) u = nextFee u e f x t v

def firstFee (p : Pop) (e f j : ℕ) (rows : ℕ → Flow.Rows) :=
  rowNat p false (p 0) e f j rows

theorem front_est (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hp : load p = q) (hj : j < 79) (up : ∀ i u, g i u ≤ 2^196)
    (drop : ∀ i, j < i → ∀ u, g i u = 0) (est : fitsBin q j g v E)
    {rows : ℕ → Flow.Rows} (safe : Saves q e f v rows)
    {i : ℕ} (hi : i ≤ j) :
    bracket (front e f (fun a b => g (i+(a.val+b.val))) p)
      (firstFee p e f (j-i) rows) (more q (more q E)) := by
  by_cases h : active p
  case neg => simp [front,sumAt,h,firstFee,rowNat,bracket,more] <;> positivity
  let W : Next := fun a _ t => rear e f (fun b => g (i+(t.val+b.val))) a
  have H := price_sweep (p := p) (r := false) (j := j-i) (E := more q E) he hf le_rfl
    (by simp) W rows (fun _ _ _ _ => rear_max he hf _ (fun _ => up _))
    (fun _ _ t ht _ => rear_nil _ (fun _ => drop _ (by omega)))
  have Z := H (fun x _ t ht u hu => by
    have hu' := hu.trans hp
    rw [show j-i-t.val = j-(i+t.val) by omega]
    rw [safe x _ (by omega) u hu']
    unfold W
    simp only [← Nat.add_assoc]
    exact rear_est he hf hu' up drop est (by omega))
  exact ⟨Z.1,Z.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (extend_le hp)))⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Average directed integer prices after the
-- selector draw, reserving one additional unit at each of six pairs.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (blockTotal)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {E : ℕ}

theorem halved {x y : ℚ} {v w : ℕ} (a : bracket x v E) (b : bracket y w E) :
    bracket ((x+y)/2) ((v+w)/2) (E+1) := by
  have e := floor_bracket (↑(v+w : ℕ) / (2:ℕ)) (by positivity)
  rw [Nat.floor_div_eq_div] at e
  unfold bracket at *
  push_cast at *
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e.1,e.2]

theorem quartered {x y u t : ℚ} {v w z h : ℕ} (a : bracket x v E)
    (b : bracket y w E) (c : bracket u z E) (d : bracket t h E) :
    bracket (((x+y)+(u+t))/4) (((v+w)+(z+h))/4) (E+1) := by
  have e := floor_bracket (↑((v+w)+(z+h) : ℕ) / (4:ℕ)) (by positivity)
  rw [Nat.floor_div_eq_div] at e
  unfold bracket at *
  push_cast at *
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]

def orders (k e f : ℕ) := (e = 8 ∨ e = 9) ∧ (if k = 1 then f = 0 else f = 8 ∨ f = 9)

abbrev Halves := ℕ → ℕ → ℕ → Flow.Rows

def charge (k j : ℕ) (rows : Halves) (p : Pop) :=
  let v := fun e f => firstFee p e f j (rows e f)
  if k = 1 then (v 8 0 + v 9 0) / 2 else ((v 8 8 + v 8 9) + (v 9 8 + v 9 9)) / 4

def Passage (q k : ℕ) (v w : Flow.Rows) :=
  ∃ rows : Halves,
    (∀ e f, orders k e f → Saves q e f v (rows e f)) ∧
    ∀ j < 79, ∀ p, load p = q → Radix.lookup 7 j w p = charge k j rows p

def inc (q E : ℕ) := more q (more q E) + 1

theorem take_step {q k j : ℕ} {v w : Flow.Rows} {g : ℕ → Pop → ℚ}
    (hj : j < 79) (up : ∀ i u, g i u ≤ 2^196)
    (drop : ∀ i, j < i → ∀ u, g i u = 0)
    (est : fitsBin q j g v E) (hw : Passage q k v w) :
    fitsBin q j (fun i => blockTotal k (fun a b => g (i+(a.val+b.val)))) w (inc q E) := by
  obtain ⟨rows,safe,readout⟩ := hw
  intro i hi p hp
  rw [readout _ (by omega) p hp]
  have C (e f : ℕ) (h : orders k e f) :
      bracket (front e f (fun a b => g (i+(a.val+b.val))) p)
        (firstFee p e f (j-i) (rows e f)) (more q (more q E)) := by
    refine front_est h.1 ?_ hp hj up drop est (safe _ _ h) hi
    have := h.2
    split at this
    · exact .inl this
    · exact .inr this
  by_cases hk : k = 1
  · simp only [blockTotal,charge,if_pos hk]
    exact halved (C 8 0 (by simp [orders,hk])) (C 9 0 (by simp [orders,hk]))
  simp only [blockTotal,charge,if_neg hk]
  exact quartered (C 8 8 (by simp [orders,hk])) (C 8 9 (by simp [orders,hk]))
    (C 9 8 (by simp [orders,hk])) (C 9 9 (by simp [orders,hk]))

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Start from the certified terminal row from
-- CodeWLiveHalf (PiHiker from matejbester #974). Carry errors over six pairs.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (histogram)
open ShrincsGolfCandidate.CodeW.Paired.Line (finalAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {U q k j : ℕ}

theorem first_est (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) : fitsBin q j (exactBin U q k j s 0) (Radix.mid q k 0) 1 := by
  intro i hi p hp
  rw [exactBin,histogram,finalAt]
  split
  next =>
    have eq : (fun t => test j (i+t)) = test (j-i) := by
      funext t
      simp only [test,show i+t = j ↔ t = j-i by omega]
    rw [eq]
    exact End.terminal_ok U s hk q lq hq p hp _ (by omega)
  next bad =>
    have zero : Radix.lookup 7 (j-i) (Radix.mid q k 0) p = 0 := by
      unfold Radix.lookup
      split
      next h =>
        unfold active at bad
        rw [show p 0 = 0 by omega,Radix.no_mid _ _ _ _ (by omega), Radix.get_zero]
      next => rfl
    simp [zero,bracket]

def slack (q d : ℕ) := 1+d*(2*(q+1+78*24*2^20+1)+1)

def Sequence (q k d : ℕ) (w : ℕ → Rows) :=
  w 0 = Radix.mid q k 0 ∧ ∀ t < d, Passage q k (w t) (w (t+1))

theorem stack_est (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (d : ℕ) (w : ℕ → Rows) (hw : Sequence q k d w) :
    fitsBin q j (exactBin U q k j s d) (w d) (slack q d) := by
  induction d with
  | zero =>
    rw [hw.1,show slack q 0 = 1 by simp [slack]]
    exact first_est _ _ hk lq hq hj
  | succ d ih =>
    have prev := ih ⟨hw.1,fun t ht => hw.2 t (by omega)⟩
    rw [show slack q (d+1) = inc q (slack q d) by unfold slack inc more; ring]
    exact take_step hj (exact_max s d) (exact_nil s d) prev (hw.2 d (by omega))

theorem stack_result (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (w : ℕ → Rows) (hw : Sequence q k 6 w)
    (p : Pop) (hp : load p = q) :
    bracket (exactBin U q k j s 6 0 p) (Radix.lookup 7 j (w 6) p) (slack q 6) :=
  stack_est U s hk lq hq hj 6 w hw 0 (Nat.zero_le _) p hp

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits.sparse by PiHiker via
-- matejbester #974. Keep both hit counts, including a zero first coordinate.
namespace Pair54.Row.Live.Radix
open Flow Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def eligible (m : ℕ) (xs : List ℕ) :=
  ordered 0 xs && xs.all fun x =>
    let p := childKey x
    decide (p.1+p.2 ≤ m) && decide (x >>> 8 < B^24)

theorem joint_sparse (m j : ℕ) (xs : List ℕ) (c : Cell → ℚ) (v : Cell → ℕ)
    (h : eligible m xs = true)
    (hd : ∀ i t, i+t ≤ m → ∀ d < 24,
      truncateCoeff (c (⟨i,t⟩,d)) = get (pick (i,t) xs) d)
    (skip : ∀ i, j < i.2 → v i = 0) :
    roundedDot (Live.cells m) c v =
      localAt xs (fun i t d => v (⟨i,t⟩,j-d)) j := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let S := (range (m+1)).sigma fun _i => range (m+1-_i)
  have changeC (p : Σ _ : ℕ, ℕ) (hp : p ∈ S) (d : ℕ) (hd' : d ∈ range 24) :
      truncateCoeff (c (p,d)) * v (p,d) = get (pick (p.1,p.2) xs) d * v (p,d) := by
    simp only [S,mem_sigma,mem_range] at hp
    rw [hd _ _ (by omega) _ (mem_range.mp hd')]
  unfold roundedDot Live.cells localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  rw [sum_product,sum_congr rfl (fun p hp => sum_congr rfl (changeC p hp))]
  simp only [pick_sum _ xs (ordered_keys h.1).1,sum_mul,List.length_map]
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  let x := xs.getD n 0
  have hx : x ∈ xs := by rw [show x = _ from List.getD_eq_getElem xs 0 (mem_range.mp hn)]; exact List.getElem_mem _
  obtain ⟨sz,small⟩ := h.2 x hx
  let p : Σ _ : ℕ, ℕ := ⟨(childKey x).1,(childKey x).2⟩
  have hp : p ∈ S := by simp only [S,p,mem_sigma,mem_range]; omega
  rw [sum_eq_single_of_mem p hp]
  · simp only [show xs.getD n 0 = x from rfl,show (p.1,p.2) = childKey x from rfl,if_true]
    rw [convolution j _ small _ (fun d hd => skip _ hd)]
    have en : (xs.map (· >>> 8)).getD n 0 = x >>> 8 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn),List.getElem_map]
      exact congrArg (· >>> 8) (List.getD_eq_getElem _ _ (mem_range.mp hn)).symm
    rw [en]
    exact sum_congr rfl fun d he => by rw [show j-(j-d)=d by have := mem_range.mp he; omega]; rfl
  · intro y _ ne
    have neq : childKey x ≠ (y.1,y.2) := by
      intro e
      apply ne
      simp [p,e]
    exact sum_eq_zero fun d _ => by rw [if_neg neq,zero_mul]

end
end Pair54.Row.Live.Radix

-- 2026-12-18, Kasimir. Adapted from CodeWLiveAxis by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


def Ended (q k : ℕ) (w : ℕ → Rows) :=
  Sequence q k 6 w ∧ ∃ f, w 6 = Flow.cells q 7 f

variable {w : ℕ → Rows}
theorem over_cap (bad : 7 < a+b) (hb : b < 8) (hw : Ended q k w) (j h e : ℕ) :
    lowAt 7 (w 6) a j h b e = 0 := by
  cases h with
  | zero =>
    rw [lowAt,hw.2.choose_spec,at_cells _ _ _ _ _ _ hb,if_neg (by omega),get_zero]
  | succ h => rw [lowAt,if_neg (not_le.mpr bad)]

theorem head_low (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h b e t : ℕ) (hb : b < 8) :
    (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) =
      lowAt 7 (w 6) a j h b e := by
  induction h generalizing b e t with
  | zero =>
    change (if b < 7+1-a then get (atH (w 6) a b e) j else 0) = _
    split
    · rfl
    · exact (over_cap (by omega) hb hw j 0 e).symm
  | succ h ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 2 g p =
        (14*g (addClass p 3)+(g (addClass p 1)+g (addClass p 2)))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 1 * _ + 1 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_add,one_mul,one_mul,add_comm]
    rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ hb,ih _ _ _ hb]
    have eq (b e t : ℕ) (bad : 7 < a+b) :
        (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) = 0 := by
      clear ih
      induction h generalizing b e t with
      | zero => exact if_neg (show ¬ b < 7+1-a by omega)
      | succ h ih =>
        rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ bad,ih _ _ _ (by omega),ih _ _ _ bad]
    rw [lowAt]
    split
    · rw [ih _ _ _ (by omega)]
    · rw [eq _ _ _ (by omega),over_cap (by omega) hb hw,over_cap (by omega) hb hw]

theorem head_rest (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h o e t : ℕ) :
    (roundedBackground 1 3)^[o] ((roundedBackground 1 2)^[h] (lookup 7 j (w 6)))
      (state4 a 0 e t) = restAt 7 (w 6) a j h o e := by
  induction o generalizing e t with
  | zero => exact head_low hw j ha _ _ _ _ (by decide)
  | succ o ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 3 g p =
        (14*g (addClass p 3)+2*g (addClass p 2))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 0 * _ + 2 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_mul,zero_add,zero_add,add_comm]
    rw [iterate_succ_apply',step,add2,add3,ih,ih,restAt]



theorem lead_suffix (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (ha : 0 < a) (e t : ℕ) (hp : a+e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 a 0 e t))
      (restAt 7 (w 6) a (j-i) (p 2) (p 3) e) (slack q 6+p 2+p 3) := by
  rw [← head_rest hw _ ha _ _ _ t]
  apply propagate_error (by decide)
  intro u hu
  simp [load,state4,Fin.sum_univ_four] at hu
  exact stack_est U s hk lq hq hj 6 w hw.1 i hi u (by rw [load,Fin.sum_univ_four]; omega)

theorem lead_zero (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (e t : ℕ) (hp : e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 0 0 e t))
      0 (slack q 6+p 2+p 3) := by
  let v := lookup 7 (j-i) (w 6)
  have keep (c : Fin 4) (m : ℕ) (f : Pop → ℕ) (z : ∀ x : Pop, x 0 = 0 → f x = 0) :
      ∀ x : Pop, x 0 = 0 → (roundedBackground 1 c)^[m] f x = 0 := by
    induction m with
    | zero => exact z
    | succ m ih =>
      intro x hx
      have empty (d : Fin 4) (hd : d ≠ 0) : addClass x d 0 = 0 := by simp [addClass,hx,hd]
      have zero : traffic 1 c 0 = 0 := by unfold traffic; split_ifs <;> rfl
      unfold roundedBackground at ih
      rw [iterate_succ_apply',roundedBackground,rounded,Fin.sum_univ_four,zero,
        ih _ (empty 1 (by decide)),ih _ (empty 2 (by decide)),ih _ (empty 3 (by decide))]
      simp
  have z : ∀ x : Pop, x 0 = 0 → v x = 0 := by
    intro x hx
    rw [show v x = _ from lookup.eq_def _ _ _ _,hx]
    split
    next h => rw [hw.2.choose_spec,no_cells _ _ _ (by omega),get_zero]
    next => rfl
  have zero := keep 3 (p 3) _ (keep 2 (p 2) v z) (state4 0 0 e t) rfl
  have err := propagate_error (r := 1) (by decide) p (exactBin U q k j s 6 i) v
    (slack q 6) (state4 0 0 e t) (fun u hu => stack_est U s hk lq hq hj 6 w hw.1 i hi u
      (by rw [hu]; simpa [load,state4,Fin.sum_univ_four] using hp))
  rw [propagateNat,zero] at err
  exact err

def afterOne (w : ℕ → Rows) (j h o : ℕ) (i : Cell) :=
  if j < i.2 ∨ i.1.1 = 0 then 0 else
    restAt 7 (w 6) i.1.1 (j-i.2) h o i.1.2

theorem lead_one (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (κ : State q) (hm : population κ 0 + population κ 1 ≤ 7)
    (hj : j < 79) :
    let p := population κ
    bracket (localStep U s 1 κ fun x t =>
      x^k * exactBin U q k j s 6 (fine 1 p x) t)
      (roundedDot (Live.cells (p 0+p 1)) (Live.coeff U s 1 (p 0) (p 1) k)
        (afterOne w j (p 2) (p 3)))
      (slack q 6+p 2+p 3+78*24*2^20+1) := by
  let p := population κ
  let F := exactBin U q k j s 6
  have drop (d) (hd : j < d) (u) : F d u = 0 := exact_nil s 6 d hd u
  apply fine_step U s (r := 1) (by decide) κ k (slack q 6+p 2+p 3) F _
    (by omega) hm (drop _ hj)
  intro i hi
  refine ⟨transfer_le (by decide) _ _ _ _ (transfer_le (by decide) _ _ _ _ ?_) _,?_⟩
  · intro u; exact exact_max s 6 _ _
  by_cases big : j < i.2
  · have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ big,zero_mul]
    rw [eq,propagate_mul,zero_mul,afterOne,if_pos (Or.inl big)]
    simp [bracket]
    positivity
  have sz := rebuild_load _ hi
  have pop := population_load κ
  simp [load,Fin.sum_univ_four,rebuild] at sz pop
  simp only [afterOne,or_iff_right big]
  unfold rebuild
  split
  next hz =>
    rw [hz]
    exact lead_zero U s hk lq hq hw _ (by omega) _ _ _ (by omega) hj
  next hz => exact lead_suffix U s hk lq hq hw _ (by omega) _ (by omega) _ _ (by omega) hj

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Separate the two opening draws before
-- instantiating the actual route, so the kernel never evaluates a draw.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live (population portion nextState fine Pop Sample)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {q k U : ℕ}

theorem separate (p : Sample q 0 → ℚ) (z : Sample q 0 → Sample q 1 → ℚ)
    (tail : Sample q 0 → Sample q 1 → (Fin 6 → Seen (Fin q)) → (Fin q → Stop) → ℚ)
    (mark : Sample q 0 → Sample q 1 → (Fin 6 → Seen (Fin q)) → (Fin q → Stop) → ℚ)
    (target : Sample q 0 → Sample q 1 → ℚ)
    (eq : ∀ a b, umean (Fin 6 → Seen (Fin q)) (fun d => umean (Fin q → Stop)
      (fun x => tail a b d x * mark a b d x)) = target a b) :
    umean (Input q) (fun d =>
      let a := draw0 d.1
      let b := draw1 d.2.1
      p a * (z a b * tail a b d.2.2.1 d.2.2.2) * mark a b d.2.2.1 d.2.2.2) =
    umean (Sample q 0) (fun a => p a * umean (Sample q 1) fun b => z a b * target a b) := by
  rw [← sample0_eq,umean_prod]
  apply umean_congr
  intro a
  simp only [mul_assoc]
  rw [umean_mul_left]
  apply congrArg (_ * ·)
  rw [← sample1_eq,umean_prod]
  apply umean_congr
  intro b
  dsimp only
  rw [umean_mul_left]
  apply congrArg (_ * ·)
  rw [umean_prod]
  exact eq _ _

theorem separate_map (F : ℕ → ℚ) (a b : ℕ) (x : Option ℕ) :
    useAt F (x.map fun j => a+(b+j)) = useAt (fun j => F (a+(b+j))) x := by
  cases x <;> rfl

theorem joined (U : ℕ) (hk : k = 1 ∨ k = 2) (s : Bool)
    (F : ℕ → ℚ) (v : State (Fin q)) (a b : ℕ) :
    umean (Fin 6 → Seen (Fin q)) (fun d => umean (Fin q → Stop)
      (fun x => pathProduct k (fun t => Live.portion U s 14 t (drawLast x) ^ k)
        6 (fun _ => middle) start d v *
       useAt F ((guardLabel U s x (suffix q v d)).map fun j => a+(b+j)))) =
    histogram k (finalAt U q k s fun i => F (a+(b+i))) 6 0 (population v) := by
  refine Eq.trans ?_ (full_charge U hk s (fun n => F (a+(b+n))) v)
  apply umean_congr
  intro z
  apply umean_congr
  intro h
  exact congrArg (_ * ·) (separate_map F a b (guardLabel U s h (suffix q v z)))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both opening rounds use the same scores as
-- the certified one-round tables, applied to the joint middle law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live (population portion nextState fine Pop Sample)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {q k U : ℕ}

def label (U : ℕ) (s : Bool) (v : State (Fin q)) (d : Input q) :=
  let v1 := nextState 0 v (draw0 d.1)
  let v2 := nextState 1 v1 (draw1 d.2.1)
  let a := fine 0 (population v) (portion U s 0 v (draw0 d.1))
  let b := fine 1 (population v1) (portion U s 1 v1 (draw1 d.2.1))
  (guardLabel U s d.2.2.2 (suffix q v2 d.2.2.1)).map fun j => a+(b+j)

def headsAt (U k : ℕ) (s : Bool) (F : ℕ → ℚ) (v : State (Fin q)) :=
  umean (Sample q 0) fun x =>
    let v1 := nextState 0 v x
    let a := fine 0 (population v) (portion U s 0 v x)
    portion U s 0 v x ^ k * umean (Sample q 1) fun y =>
      let v2 := nextState 1 v1 y
      let b := fine 1 (population v1) (portion U s 1 v1 y)
      portion U s 1 v1 y ^ k * histogram k
        (finalAt U q k s fun i => F (a+(b+i))) 6 0 (population v2)

theorem price_heads (U : ℕ) (hk : k = 1 ∨ k = 2) (s : Bool)
    (F : ℕ → ℚ) (v : State (Fin q)) :
    umean (Input q) (fun d => charged U s v d k * useAt F (label U s v d)) =
      headsAt U k s F v := by
  let y := fun x => nextState 0 v x
  let t := fun x z => nextState 1 (y x) z
  let a := fun x => fine 0 (population v) (portion U s 0 v x)
  let b := fun x z => fine 1 (population (y x)) (portion U s 1 (y x) z)
  exact separate (q := q)
    (fun x => portion U s 0 v x ^ k)
    (fun x z => portion U s 1 (y x) z ^ k)
    (fun x z d h => pathProduct k (fun w => portion U s 14 w (drawLast h) ^ k)
      6 (fun _ => middle) start d (t x z))
    (fun x z d h => useAt F ((guardLabel U s h (suffix q (t x z) d)).map
      fun j => a x + (b x z + j)))
    (fun x z => histogram k (finalAt U q k s fun i => F (a x+(b x z+i)))
      6 0 (population (t x z)))
    (fun x z => joined U hk s F (t x z) (a x) (b x z))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both opening rounds use the same scores as
-- the certified one-round tables, applied to the joint middle law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live (population portion nextState fine Pop Sample)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {q k U : ℕ}

def completeLabel (w : World U q) :=
  label U (tag w.1.val) (beginAt w.1 w.2.1) w.2.2

def priced (U q k : ℕ) (F : ℕ → ℚ) :=
  umean (Fin U) fun u => umean (Fin q → Fin 64) fun V =>
    headsAt U k (tag u.val) F (beginAt u V)

theorem group_world (U q : ℕ) [NeZero U] (f : World U q → ℚ)
    (g : Fin U → (Fin q → Fin 64) → ℚ)
    (he : ∀ u v, umean (Input q) (fun d => f (u,v,d)) = g u v) :
    umean (World U q) f = umean (Fin U) (fun u => umean (Fin q → Fin 64) (g u)) := by
  rw [umean_prod]
  apply umean_congr
  intro u
  rw [umean_prod]
  exact umean_congr (he u)

theorem exact_weight (U q : ℕ) [NeZero U] (hk : k = 1 ∨ k = 2) (F : ℕ → ℚ) :
    umean (World U q) (fun w => score k w * useAt F (completeLabel w)) =
      priced U q k F :=
  group_world U q (fun w => score k w * useAt F (completeLabel w))
    (fun u v => headsAt U k (tag u.val) F (beginAt u v))
    (fun u v => price_heads U hk (tag u.val) F (beginAt u v))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both opening rounds use the same scores as
-- the certified one-round tables, applied to the joint middle law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live (population portion nextState fine Pop Sample)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {q k U : ℕ}

theorem label_point (x : Option ℕ) (j : ℕ) (z : ℚ) :
    (if x = some j then z else 0) = z * useAt (fun i => if i = j then 1 else 0) x := by
  cases x <;> simp [useAt,mul_ite]

theorem labelled (U q : ℕ) [NeZero U] (hk : k = 1 ∨ k = 2) (j : ℕ) :
    umean (World U q) (fun w => if completeLabel w = some j then score k w else 0) =
      priced U q k (fun i => if i = j then 1 else 0) :=
  Eq.trans (umean_congr fun w => label_point (completeLabel w) j (score k w))
    (exact_weight U q hk (fun i => if i = j then 1 else 0))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. The first 79 score bins may earn credit.
-- The omitted bin retains the full raw price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q k U : ℕ} [NeZero U]

def project : Option ℕ → Fin 80
  | none => 0
  | some i => if h : i < 79 then (⟨i,h⟩ : Fin 79).succ else 0

theorem project_eq (x : Option ℕ) (j : Fin 79) :
    project x = j.succ ↔ x = some j.val := by
  have hz : (0 : Fin 80) ≠ j.succ := (Fin.succ_ne_zero j).symm
  cases x with
  | none => rw [project]; exact iff_of_false hz (by simp)
  | some i =>
    rw [project,Option.some.injEq]
    by_cases hi : i < 79
    · rw [dif_pos hi]
      change (⟨i,hi⟩ : Fin 79).succ = j.succ ↔ _
      constructor
      · intro h
        have := congrArg Fin.val h
        change i+1 = j.val+1 at this
        exact Nat.add_right_cancel this
      · intro h
        exact congrArg Fin.succ (Fin.ext h)
    · rw [dif_neg hi]
      exact iff_of_false hz (by omega)

def index (w : World U q) := project (completeLabel w)
def row (U q k : ℕ) (j : Fin 79) := priced U q k (fun i => if i = j.val then 1 else 0)

theorem index_eq (U q : ℕ) [NeZero U] (hk : k = 1 ∨ k = 2) (j : Fin 79) :
    component (index (U := U) (q := q)) k j.succ = row U q k j := by
  rw [row,← labelled U q hk]
  simp only [component,index,project_eq]

theorem score_range (w : World U q) : score 1 w ≤ 1 ∧ 0 ≤ score 2 w := by
  rw [score,score,← charge_eq,← charge_eq,pow_one]
  refine ⟨?_,sq_nonneg _⟩
  unfold mass
  refine le_trans (umean_mono ?_) (umean_const View.Ranks 1).le
  intro x
  split <;> norm_num

theorem unscored (U q : ℕ) [NeZero U] :
    component (index (U := U) (q := q)) 1 0 ≤ 1 ∧
    0 ≤ component (index (U := U) (q := q)) 2 0 := by
  constructor
  · refine le_trans (umean_mono ?_) (umean_const (World U q) 1).le
    intro w
    split
    · exact (score_range _).1
    · norm_num
  · refine le_trans (umean_const (World U q) 0).ge (umean_mono ?_)
    intro w
    split
    · exact (score_range _).2
    · exact le_rfl

def adjust (x : ℕ) (f : Fin 79 → ℕ) : Fin 80 → ℕ := Fin.cases x f

theorem computed (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    {c : ℕ} (hc : 0 < c) (m v : Fin 79 → ℕ)
    (hu1 : ∀ i, row U q 1 i ≤ (m i : ℚ)/c) (hu2 : ∀ i, (v i : ℚ)/c ≤ row U q 2 i) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun y =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) y)) ≤
      Live.High.Cache.Paired.pairedMean U q 2 -
      (↑(∑ j, credit p d (m j) (v j)) : ℚ)/c := by
  have E : ∑ j, credit p d (adjust c m j) (adjust 0 v j) = ∑ j, credit p d (m j) (v j) := by
    rw [Fin.sum_univ_succ]
    simp [adjust,credit]
  rw [← E]
  refine deduct (q := q) (c := (c:ℚ)) hu ht hd hp (by positivity) index (adjust c m) (adjust 0 v) ?_ ?_
  · intro j
    cases j using Fin.cases with
    | zero =>
      simpa [adjust,div_self (by positivity : (c:ℚ) ≠ 0)] using (unscored U q).1
    | succ i =>
      rw [index_eq _ _ (.inl rfl)]
      exact hu1 i
  · intro j
    cases j using Fin.cases with
    | zero => simpa [adjust] using (unscored U q).2
    | succ i =>
      rw [index_eq _ _ (.inr rfl)]
      exact hu2 i

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Exchangeability at the two opening draws.
-- Follows CodeWLiveChain.anonymous by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
open ShrincsGolfCandidate.CodeW.Paired (histogram)
open ShrincsGolfCandidate.CodeW.Paired.Line (headsAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q a b k j m i : ℕ}

def draw (U q k : ℕ) (s : Bool) (r : Fin 15)
    (F : ℕ → Pop → ℚ) (p : Pop) :=
  umean (Sample q r) fun x =>
    let v := representative q p
    let y := portion U s r v x
    y^k * F (fine r p y) (population (nextState r v x))

theorem draw_eq (U k : ℕ) (s : Bool) (r : Fin 15)
    (F : ℕ → Pop → ℚ) (v : State q) :
    draw U q k s r F (population v) =
      umean (Sample q r) (fun d => portion U s r v d ^ k *
        F (fine r (population v) (portion U s r v d)) (population (nextState r v d))) := by
  let t := representative q (population v)
  have he : population t = population v := by
    have H : ∃ η : State q, population η = population v := ⟨v,rfl⟩
    rw [show t = _ from representative.eq_def _ _,dif_pos H]
    exact H.choose_spec
  obtain ⟨e,h⟩ := reindex he
  conv => rhs; rw [← umean_equiv (permute r e)]
  rw [draw]
  apply umean_congr
  intro d
  simp only [portion_perm U s _ e h,← next_perm r e h d] <;> rfl

theorem draw_step (U k : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 14)
    (F : ℕ → Pop → ℚ) (v : State q) :
    draw U q k s r F (population v) =
      localStep U s r v (fun x p => x^k * F (fine r (population v) x) p) := by
  rw [draw_eq,← localStep_eq U s hr]

def suffix1 (U q k j : ℕ) (s : Bool) :=
  draw U q k s 1 (exactBin U q k j s 6)

def shiftTest (U q k j : ℕ) (s : Bool) (d : ℕ) :=
  if j < d then (fun _ : Pop => (0:ℚ)) else suffix1 U q k (j-d) s

def eval (U q k j : ℕ) (s : Bool) :=
  draw U q k s 0 (shiftTest U q k j s)

theorem shift_hist (k : ℕ) (F G : ℕ → Pop → ℚ) (t : ℕ) (h : ∀ i, G i = F (t+i))
    (d i : ℕ) : histogram k G d i = histogram k F d (t+i) := by
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    rw [histogram,histogram]
    simp only [ih,Nat.add_assoc]

theorem shift_bin (U k j a b : ℕ) (s : Bool) (p : Pop) :
    histogram k (ShrincsGolfCandidate.CodeW.Paired.Line.finalAt U q k s fun i => test j (a+(b+i))) 6 0 p =
      exactBin U q k j s 6 (a+b) p := by
  have H (i : ℕ) : ShrincsGolfCandidate.CodeW.Paired.Line.finalAt U q k s (fun z => test j (a+(b+z))) i =
      ShrincsGolfCandidate.CodeW.Paired.Line.finalAt U q k s (test j) (a+b+i) := by
    funext u
    simp only [ShrincsGolfCandidate.CodeW.Paired.Line.finalAt,Nat.add_assoc]
  exact congrFun (shift_hist k _ _ (a+b) H 6 0) p

theorem shift_eval (U k j a : ℕ) (s : Bool) (v : State q) :
    shiftTest U q k j s a (population v) =
      umean (Sample q 1) (fun d => portion U s 1 v d ^ k *
        exactBin U q k j s 6 (a+fine 1 (population v) (portion U s 1 v d))
          (population (nextState 1 v d))) := by
  rw [shiftTest]
  split
  next big =>
    refine Eq.trans (umean_const (Sample q 1) (0:ℚ)).symm ?_
    exact umean_congr fun d => by rw [exact_nil _ _ _ (by omega),mul_zero]
  next small =>
    rw [suffix1,draw_eq]
    apply umean_congr
    intro x
    have H (b : ℕ) : exactBin U q k (j-a) s 6 b = exactBin U q k j s 6 (a+b) := by
      unfold exactBin
      apply shift_hist
      intro i
      funext u
      simp only [ShrincsGolfCandidate.CodeW.Paired.Line.finalAt,test,Nat.add_assoc,show ∀ z, a+z = j ↔ z = j-a from fun _ => by omega]
    rw [H]

theorem heads_eq (U k j : ℕ) (s : Bool) (v : State q) :
    eval U q k j s (population v) = headsAt U k s (test j) v := by
  rw [eval,draw_eq,headsAt]
  apply umean_congr
  intro x
  dsimp only
  rw [shift_eval]
  apply congrArg (_ * ·)
  apply umean_congr
  intro y
  rw [shift_bin]

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}

def before1 (U q k j : ℕ) (s : Pop) :=
  (3*suffix1 U q k j true s + 5*suffix1 U q k j false s)/8

theorem suffix1_upper (U q k j : ℕ) (s : Bool) (p : Pop) :
    suffix1 U q k j s p ≤ 2^196 := by
  rw [suffix1,draw]
  refine le_trans (umean_mono ?_) (umean_const (Sample q 1) ((2 : ℚ)^196)).le
  intro d
  dsimp only
  have B := portion_bounds U s (representative q p) d
  exact le_trans (mul_le_mul_of_nonneg_left (exact_max s 6 _ _) (pow_nonneg B.1 _))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ B.1 B.2))

theorem suffix1_none {p : Pop} (hp : load p = q) (hj : j < 79)
    (bad : 7 < p 0+p 1 ∨ p 0 = 0) (U k : ℕ) (s : Bool) : suffix1 U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 1) : fine 1 (population κ) (portion U s 1 κ d) = 79 := by
    by_cases big : 7 < population κ 0 + population κ 1
    · simp [fine,big]
    have no (a : Slot 1) : ¬ accepts U s 1 κ d a := by
      intro hit
      have := High.opened_all (by decide : (1 : Fin 15).val < 14) (bad.resolve_left big) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 1 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [suffix1,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 1) (0:ℚ))
  exact umean_congr fun d => by rw [score79,exact_nil _ _ _ hj,mul_zero]

def oneRow (w : ℕ → Rows) (U q k j : ℕ) (s : Bool) (p : Pop) :=
  localAt ((second U k s).getD (12*p 0+p 1) [])
    (fun i e r => restAt 7 (w 6) i r (p 2) (p 3) e) j

theorem suffix1_ok (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (suffix1 U q k j s p) (oneRow w U q k j s p)
      (slack q 6+q+78*24*2^20+1) := by
  obtain ⟨κ,e⟩ := realize p hp
  have step := lead_one U s hk lq hq hw κ (by rw [e]; exact hm) hj
  dsimp only at step
  rw [e] at step
  have key := sparse _ j _ _ (afterOne w j (p 2) (p 3))
    (valid_at (second_valid U k s) (by omega) (hm.trans (by decide)))
    (h _ _ ha (by omega) hm) (by intro i h; simp [afterOne,h])
  have zero (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) :
      afterOne w j (p 2) (p 3) i = 0 := by
    simp only [Retained] at hn
    rw [afterOne]
    split
    · rfl
    next t =>
      have hi : 7 < i.1.1 := by omega
      have z (o e : ℕ) : restAt 7 (w 6) i.1.1 (j-i.2) (p 2) o e = 0 := by
        induction o generalizing e with
        | zero => exact over_cap (by omega) (by decide) hw _ _ _
        | succ o ih => simp [restAt,ih]
      exact z _ _
  rw [key zero] at step
  have eq : suffix1 U q k j s p =
      localStep U s 1 κ (fun x t => x^k * exactBin U q k j s 6 (fine 1 p x) t) := by
    rw [suffix1,← e,draw_step U k s (by decide : (1:Fin 15).val < 14)]
  rw [eq]
  rw [load,Fin.sum_univ_four] at hp
  have one : localAt ((second U k s).getD (12*p 0+p 1) [])
      (fun i t d => afterOne w j (p 2) (p 3) (⟨i,t⟩,j-d)) j = oneRow w U q k j s p := by
    unfold oneRow localAt dots
    apply congrArg (fun x : ℕ => x / 2^176)
    refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
    have hx := valid_at (second_valid U k s) (by omega) (hm.trans (by decide))
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
    rw [mem_range,List.length_map] at hn
    have pos := (hx.2 _ (List.getElem_mem hn)).1
    simp only [List.getD_eq_getElem _ 0 hn]
    have := mem_range.mp he
    simp only [afterOne,childKey] at pos ⊢
    rw [if_neg (by omega),show j-(j-d)=d by omega]
  rw [one] at step
  exact ⟨step.1,step.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩


def suffixErr := 13*(78*24*2^20 + 30) + 11

theorem mix_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (before1 U q k j p) (mixAt q 7 (w 6) (second U k false)
      (second U k true) (p 0) (p 1) (p 2) j) suffixErr := by
  have lane (s) := suffix1_ok s hk lq hq hw (h s) p hp ha hm hj
  have b := mix_error (lane true) (lane false)
  rw [add_comm (3 * oneRow _ _ _ _ _ _ _)] at b
  rw [load,Fin.sum_univ_four] at hp
  rw [mixAt,show q - p 0 - p 1 - p 2 = p 3 by omega]
  exact ⟨b.1,b.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold suffixErr slack; omega)))⟩

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def nextBin (w : ℕ → Rows) (U q k j a b h t : ℕ) :=
  if a = 0 then 0 else expandAt q 7 (weights U 2) (weights U 3) (w 6)
    (second U k false) (second U k true) a j t b h

theorem next_zero (w : ℕ → Rows) (U q k j a b h t : ℕ) (bad : 7 < a+b ∨ a = 0) :
    nextBin w U q k j a b h t = 0 := by
  by_cases z : a = 0
  · simp [nextBin,z]
  cases t <;> simp only [nextBin,z,if_false,expandAt,not_le.mpr (bad.resolve_right z)]

theorem next_up (w : ℕ → Rows) (U q k j a b h t : ℕ) :
    nextBin w U q k j a b h (t+1) =
      let y := weights U 2
      let z := weights U 3
      (y * nextBin w U q k j a (b+1) h t + ((3*y+4*z)*nextBin w U q k j a b (h+1) t +
        12*(y+z)*nextBin w U q k j a b h t))/1024 := by
  by_cases bad : 7 < a+b ∨ a = 0
  · simp only [next_zero w _ _ _ _ a b _ _ bad,next_zero w _ _ _ _ a (b+1) _ _ (by omega),
      mul_zero,add_zero,Nat.zero_div]
  · simp only [nextBin,show a ≠ 0 by omega,if_false,expandAt,if_pos (show a+b ≤ 7 by omega)]

def decay (U t : ℕ) : ℚ := rate U ^ t * suffixErr + t

theorem decay_nn (U t : ℕ) : 0 ≤ decay U t := by
  have := (rate_bounds U).1
  unfold decay
  positivity

theorem spread_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (hj : j < 79)
    (a b e o t : ℕ) (sz : a+b+e+o+t = q) :
    let x := (spread U ^ t) (before1 U q k j) (state4 a b e o)
    let v := nextBin w U q k j a b e t
    (v:ℚ) ≤ x ∧ x ≤ v+decay U t := by
  dsimp only
  induction t generalizing b e o with
  | zero =>
    rw [pow_zero,Module.End.one_apply,decay,pow_zero,one_mul,Nat.cast_zero,add_zero]
    have hp : load (state4 a b e o) = q := by simpa [load,Fin.sum_univ_four,state4] using sz
    by_cases bad : 7 < a+b ∨ a = 0
    · have z := suffix1_none hp hj (show 7 < state4 a b e o 0 + state4 a b e o 1 ∨
          state4 a b e o 0 = 0 from bad) U k
      simp [before1,z,next_zero w _ _ _ _ _ _ _ _ bad]
    · rw [nextBin,if_neg (by omega),expandAt,if_pos (by omega)]
      have base := mix_ok hk lq hq hw h (state4 a b e o) hp (show 0 < a by omega) (show a+b ≤ 7 by omega) hj
      rw [show state4 a b e o 0 = a from rfl,show state4 a b e o 1 = b from rfl,show state4 a b e o 2 = e from rfl] at base
      exact base
  | succ t ih =>
    rw [pow_succ',Module.End.mul_apply,spread_apply,next_up]
    have est := rounding _ _ _ _ _ _ _ (ih (b+1) e o (by omega))
      (ih b (e+1) o (by omega)) (ih b e (o+1) (by omega)) (y := weights U 2) (z := weights U 3)
    refine ⟨est.1,est.2.trans (add_le_add le_rfl ?_)⟩
    change rate U * decay U t + 1 ≤ decay U (t+1)
    rw [decay,decay,pow_succ']
    push_cast
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) t) (rate_bounds U).2]

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}

theorem first_dot (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (ha : p 0 < 8) (hm : p 0+p 1 ≤ 11) (U k : ℕ) :
    eval U q k j s p = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff U s 0 (p 0) (p 1) k i *
        propagate 0 p (shiftTest U q k j s i.2) (rebuild (p 0+p 1) i) := by
  obtain ⟨κ,rfl⟩ := realize p hp
  let F := shiftTest U q k j s
  have eq (x : ℚ) (p : Pop) :
      propagate 0 (population κ) (fun t => x^k * F (fine 0 (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate 0 (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := by simp [F,shiftTest,hj]
      rw [if_pos h,show fine 0 (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp [fine,h,not_le.mpr ha,not_lt.mpr hm]
  rw [eval,draw_step U k s (by decide : (0 : Fin 15).val < 14),
    local_rank U s (by decide),rankStep_zero U s (by decide)]
  change rankLaw _ _ _ _ _ (fun x p => propagate 0 (population κ)
    (fun t => x^k * F (fine 0 (population κ) x) t) p) = _
  simp only [eq]
  exact local_dot U s (by decide : (0 : Fin 15).val < 14) κ k
    (fun d => propagate 0 (population κ) (F d))

theorem pushed (s : Bool) (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (eval U q k j s) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U s 0 a b k i *
        (spread U ^ t) (shiftTest U q k j s i.2) (rebuild (a+b) i) := by
  rw [out_group]
  simp only [spread_sum U t a b,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  rw [first_dot s hj _ hp ha hm U k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def both (U q k j : ℕ) : Pop → ℚ :=
  (3/8:ℚ) • eval U q k j true + (5/8:ℚ) • eval U q k j false

def tailBin (U q k j : ℕ) (i : Cell) :=
  if j < i.2 then (fun _ : Pop => (0:ℚ)) else before1 U q k (j-i.2)

theorem tail_mix (U q k j : ℕ) (i : Cell) :
    tailBin U q k j i =
      (3/8:ℚ) • shiftTest U q k j true i.2 + (5/8:ℚ) • shiftTest U q k j false i.2 := by
  funext p
  simp only [tailBin,shiftTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  · rw [before1]; ring

theorem pushed_mix (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U false 0 a b k i *
        (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i) := by
  have e : Live.coeff U true 0 a b k = Live.coeff U false 0 a b k := rfl
  simp only [both,tail_mix,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pushed _ hj a b t sz ha hm,e,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring



theorem initial_skip (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (bad : p 0 = 0 ∨ 8 ≤ p 0 ∨ 11 < p 0+p 1) (U k : ℕ) :
    eval U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 0) : fine 0 (population κ) (portion U s 0 κ d) = 79 := by
    by_cases large : 8 ≤ population κ 0 ∨ 11 < population κ 0 + population κ 1
    · exact if_pos (Or.inr large)
    have no (a : Slot 0) : ¬ accepts U s 0 κ d a := by
      intro hit
      have := High.opened_all (by decide : (0 : Fin 15).val < 14) (bad.resolve_right large) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 0 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [eval,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 0) (0:ℚ))
  exact umean_congr fun d => by rw [score79,shiftTest,if_pos hj,mul_zero]

theorem outer_skip (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (bad : a = 0 ∨ 8 ≤ a ∨ 11 < a+b) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) = 0 := by
  rw [out_group]
  refine sum_eq_zero fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  have z (s) := initial_skip s hj _ hp bad U k
  simp [both,z]

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def afterZero (w : ℕ → Rows) (U q k j t : ℕ) (i : Cell) :=
  if j < i.2 then 0 else nextBin w U q k (j-i.2) i.1.1 0 i.1.2 t

def startRow (w : ℕ → Rows) (U q k j a b t : ℕ) :=
  localAt ((book k).first.getD (12*a+b) [])
    (fun i e r => expandAt q 7 (weights U 2) (weights U 3) (w 6)
      (second U k false) (second U k true) i r t 0 e) j

theorem first_read (w : ℕ → Rows) (ha : 0 < a) (ha' : a < 8) (hm : a+b ≤ 11)
    (d : HeadDigits U k false 0 11 (book k).first) (q j t : ℕ) :
    roundedDot (Live.cells (a+b)) (Live.coeff U false 0 a b k) (afterZero w U q k j t) =
    startRow w U q k j a b t := by
  have hx := valid_at (first_valid k) ha' hm
  have skip (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) : afterZero w U q k j t i = 0 := by
    simp only [Retained] at hn
    simp [afterZero,next_zero w _ _ _ _ i.1.1 0 _ _ (by omega)]
  rw [sparse _ j _ _ _ hx (d _ _ ha ha' hm) (by intro i h; simp [afterZero,h]) skip]
  unfold startRow localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
  rw [mem_range,List.length_map] at hn
  have pos := (hx.2 _ (List.getElem_mem hn)).1
  have := mem_range.mp he
  simp only [afterZero,childKey,List.getD_eq_getElem _ 0 hn] at pos ⊢
  rw [if_neg (by omega),show j-(j-d)=d by omega,nextBin,if_neg (by omega)]

def rowError (U t : ℕ) := ⌈decay U t⌉₊ + 78*24*2^20 + 1

theorem start_row_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28) (hj : j < 79)
    (hw : Ended q k w) (d : HeadDigits U k false 0 11 (book k).first)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s))
    (a b t : ℕ) (sz : a+b+t=q) (ha : a < 8) (hm : a+b ≤ 11) :
    bracket ((outsideOp U ^ t) (both U q k j) (state4 a b 0 0))
      (startRow w U q k j a b t) (rowError U t) := by
  by_cases z : a = 0
  · subst a
    rw [outer_skip hj _ _ _ sz (Or.inl rfl)]
    rw [startRow,mul_zero,zero_add,no_first b k (by omega)]
    simp [localAt,dots,bracket]
  rw [pushed_mix hj _ _ _ sz ha hm,← first_read w (by omega) ha hm d]
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have hb := coeff_bounds U false (by decide : (0 : Fin 15).val < 14) κ k
  rw [e] at hb
  let val (i : Cell) := (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i)
  have bound (i : Cell) (_ : i ∈ Live.cells (a+b)) : val i ≤ 2^196 := by
    apply spread_le
    intro p
    rw [tailBin]
    split
    · norm_num
    · rw [before1]
      linarith only [suffix1_upper U q k (j-i.2) true p,
        suffix1_upper U q k (j-i.2) false p]
  have est (i : Cell) (hi : i ∈ Live.cells (a+b)) :
      bracket (val i) (afterZero w U q k j t i) ⌈decay U t⌉₊ := by
    unfold val
    rw [afterZero,tailBin]
    split
    · change bracket ((spread U ^ t) 0 _) 0 _
      rw [map_zero]
      simp [bracket]
    next le =>
      have sz' := rebuild_load _ hi
      simp only [load,Fin.sum_univ_four] at sz'
      have r := spread_ok hk lq hq hw h (show j-i.2 < 79 by omega) i.1.1 0 i.1.2
        (a+b-i.1.1-i.1.2) t (by
          change i.1.1 + 0 + i.1.2 + (a+b-i.1.1-i.1.2) = a+b at sz'
          omega)
      exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  have r := dot_error (Live.cells (a+b)) (Live.coeff U false 0 a b k) val _ _ hb.1 hb.2 bound est
  have := cells_bound hm
  exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold rowError; omega)))⟩

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Sequence slack exactBin exact_nil exact_max stack_est)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def charge (U q m : ℕ) : ℚ := q.choose m * shareIn U ^ m * rowError U (q-m)

theorem charge_nn (U q m : ℕ) : 0 ≤ charge U q m := by
  have := (share_bounds U).1
  unfold charge
  positivity

theorem total_charge (U q : ℕ) (hq : q ≤ 28) :
    ∑ m ∈ range (q+1), charge U q m + (min q 11 : ℕ) ≤ (Clip.err:ℚ) := by
  obtain ⟨pos,lim,comb⟩ := share_bounds U
  let c : ℚ := 78*24*2^20 + 30
  have bound (m : ℕ) (_hm : m ∈ range (q+1)) :
      charge U q m ≤
      shareIn U ^ m * rate U ^ (q-m) * q.choose m * suffixErr +
        shareIn U ^ m * (1:ℚ) ^ (q-m) * q.choose m * c := by
    have r : (rowError U (q-m) : ℚ) ≤ rate U ^ (q-m) * suffixErr + c := by
      have hh := Nat.ceil_lt_add_one (decay_nn U (q-m))
      have h : ((q-m : ℕ):ℚ) ≤ 28 := by exact_mod_cast (show q-m ≤ 28 by omega)
      unfold rowError
      push_cast
      unfold decay at hh ⊢
      unfold c
      linarith only [hh,h]
    unfold charge
    refine le_trans (mul_le_mul_of_nonneg_left r (by positivity)) ?_
    rw [one_pow]
    exact le_of_eq (by ring)
  have factor : (shareIn U + 1)^q ≤ 6 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add lim (le_refl 1)) q) ?_
    exact le_trans (pow_le_pow_right₀ (by norm_num) hq) (by norm_num)
  refine le_trans (add_le_add (sum_le_sum bound) le_rfl) ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← add_pow,← add_pow,comb,one_pow]
  have low : (↑(min q 11):ℚ) ≤ 11 := by exact_mod_cast min_le_right q 11
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right factor
    (by unfold c; positivity))) low) ?_
  norm_num [c,suffixErr,Clip.err]

def exactGroup (U q k j m : ℕ) :=
  (q.choose m : ℚ) * ∑ a ∈ range (m+1), drawWeight m (weights U 0) (weights U 1) a *
    (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)

def groupBin (w : ℕ → Rows) (U q k j m : ℕ) := startAt q 7 (weights U 0) (weights U 1) (weights U 2)
  (weights U 3) (w 6) (book k).first (second U k false) (second U k true) m j

def normBin (w : ℕ → Rows) (U q k j m : ℕ) := groupBin w U q k j m / 2^(6*m)

theorem group_eq (w : ℕ → Rows) (U q k j m : ℕ) :
    (↑(groupBin w U q k j m):ℚ) / (↑(2^(6*m):ℕ):ℚ) =
      (q.choose m:ℚ) * ∑ a ∈ range (min m 7 + 1),
        drawWeight m (weights U 0) (weights U 1) a * startRow w U q k j a (m-a) (q-m) := by
  rw [groupBin,startAt,Nat.cast_sum,sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (2:ℕ)^(6*m) = 64^m by rw [pow_mul]; rfl]
  unfold drawWeight startRow
  push_cast
  ring

theorem group_skip (U k : ℕ) (hj : j < 79) (hm : m ≤ q) (bad : m = 0 ∨ 11 < m) :
    exactGroup U q k j m = 0 := by
  unfold exactGroup
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  have := mem_range.mp ha
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_short (U k : ℕ) (hj : j < 79) (hm : m ≤ q) :
    exactGroup U q k j m =
    (q.choose m : ℚ) * ∑ a ∈ range (min m 7+1), drawWeight m (weights U 0) (weights U 1) a *
      (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0) := by
  unfold exactGroup
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hn
  simp only [mem_range] at ha hn
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_ok (hw : Ended q k w) (h : Heads U k) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (hm : m ≤ q) (sm : m ≤ 11) :
    let v := normBin w U q k j m
    let x := exactGroup U q k j m
    (v:ℚ) ≤ x ∧ x ≤ v + (charge U q m + 1) := by
  let W := drawWeight m (weights U 0) (weights U 1)
  let f (a : ℕ) := (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)
  let g (a : ℕ) := startRow w U q k j a (m-a) (q-m)
  let S := range (min m 7+1)
  have wp (a) : 0 ≤ W a := by unfold W drawWeight; positivity
  have est (a) (ha : a ∈ S) : bracket (f a) (g a) (rowError U (q-m)) := by
    have := mem_range.mp ha
    exact start_row_ok hk lq hq hj hw h.first h.later _ _ _ (by omega) (by omega) (by omega)
  have Z := floor_bracket (↑(groupBin w U q k j m) / (↑(2^(6*m):ℕ):ℚ)) (by positivity)
  rw [Nat.floor_div_eq_div,group_eq] at Z
  dsimp only
  rw [group_short U k hj hm]
  constructor
  · exact Z.1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (est a ha).1 (wp a)) (by positivity))
  · have total : ∑ a ∈ S, W a ≤ shareIn U ^ m := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ range (m+1) from range_mono (by omega)) (fun a _ _ => wp a)) ?_
      exact (draw_total _ _ _).le
    have b : ∑ a ∈ S, W a * f a ≤
        (∑ a ∈ S, W a * (g a : ℚ)) + shareIn U ^ m * rowError U (q-m) := by
      refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (est a ha).2 (wp a)).trans ?_
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (q.choose m))) ?_
    rw [mul_add,← mul_assoc,add_comm (charge U q m) 1,← add_assoc,charge]
    have z := Z.2
    rw [Nat.cast_one] at z
    exact add_le_add z le_rfl

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the visitor conditioning of Line.visitors
-- to the two actual marked opening draws, with their full joint suffix.
-- The seed expansion follows CodeWLiveFits by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Mean (clsN)
open ShrincsGolfCandidate.CodeW.Paired.Line (visitorEquiv beginAt headsAt residue priced tag)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j m : ℕ}

theorem visitor_price (h : m * U = 64) (hu : Lane.Route U) [NeZero U]
    (q k j : ℕ) (b : Fin U) (s : Bool) :
    umean (Fin q → Fin 64) (fun v => headsAt U k s (test j) (beginAt b v)) =
      seed U (eval U q k j s) q 0 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [← umean_equiv (visitorEquiv q h),umean_prod]
  refine Eq.trans ?_ (umean_const (Fin q → Fin m) _)
  apply umean_congr
  intro a
  rw [← seed_eq hu]
  simp only [zero_add,heads_eq]
  refine Eq.trans ?_ (start_cond hu (headsAt U k s (test j) (q:=q)) b)
  apply umean_congr
  intro v
  apply congrArg (headsAt U k s (test j))
  funext i
  exact congrArg (fun w => clsN 0 w b.val) (residue h (a i) (v i))

theorem total_seed (hu : Lane.Route U) (q k j : ℕ) :
    priced U q k (test j) = seed U (both U q k j) q 0 := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  have e : (3 * seed U (eval U q k j true) q 0 +
      5 * seed U (eval U q k j false) q 0)/8 = seed U (both U q k j) q 0 := by
    simp only [all_draws,both,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [priced,← e,← lane_mean hu]
  apply umean_congr
  intro b
  rw [visitor_price h hu]
  unfold tag
  split_ifs with h0 <;> simp [h0]

theorem bucket_group (hu : Lane.Route U) (q k j : ℕ) (hj : j < 79) :
    priced U q k (test j) =
    ∑ i ∈ range (min q 11), exactGroup U q k j (i+1) := by
  rw [total_seed hu,grouped]
  change ∑ m ∈ range (q+1), exactGroup U q k j m = _
  rw [sum_range_succ',group_skip _ _ hj (Nat.zero_le q) (.inl rfl),add_zero]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact group_skip _ _ hj (by omega) (by omega)

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Sparse signed sums, extending PairedFaces
-- with one fixed score per bucket and retaining the guest factor.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

abbrev Edges := List (ℤ × ℕ × ℕ × ℕ)

def slope (e f : ℕ) (s : Fin 24) :=
  change3 (fun x y l => if part s x y l then (target e f x y l : ℤ) else 0)

def edges (r : Bool) (e f : ℕ) (s : Fin 24) : Edges :=
  (List.range 10).flatMap fun x => (List.range 10).flatMap fun y =>
    (List.range 8).filterMap fun l =>
      let d := slope e f s x y l
      if d = 0 then none else
        some (d,face x y l,formsAt r x y l)

def evalAt (r : Bool) (a b z : ℕ) (es : Edges) :=
  List.rec (motive := fun _ => ℤ) 0 (fun p _ v =>
    v + p.1 * (↑(Nat.mul (Nat.pow p.2.2.1 a) (Nat.pow p.2.2.2 b)) * guestAt r p.2.1 z)) es

variable (r : Bool) (e f a b z : ℕ) (s : Fin 24)

theorem eval_append (u v : Edges) :
    evalAt r a b z (u ++ v) = evalAt r a b z u + evalAt r a b z v := by
  induction u with
  | nil => exact (zero_add _).symm
  | cons p xs ih =>
    let t := p.1 * (↑(p.2.2.1^a * p.2.2.2^b) * guestAt r p.2.1 z)
    change evalAt r a b z (xs ++ v) + t = (evalAt r a b z xs + t) + _
    rw [ih,add_right_comm]

theorem eval_flat (u : List ℕ) (g : ℕ → Edges) :
    evalAt r a b z (u.flatMap g) = (u.map fun i => evalAt r a b z (g i)).sum := by
  induction u with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]

theorem eval_sel (x y : ℕ) (u : List ℕ) :
    evalAt r a b z (u.filterMap fun l =>
      let d := slope e f s x y l
      if d = 0 then none else some (d,face x y l,formsAt r x y l)) =
    (u.map fun l => slope e f s x y l * dist r a b z x y l).sum := by
  induction u with
  | nil => rfl
  | cons l ls ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,← ih]
    by_cases h : slope e f s x y l = 0
    · simp only [h,if_true,zero_mul,zero_add]
    · simp only [if_neg h]
      rw [add_comm]
      rfl

theorem eval_range (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]

theorem eval_price :
    (evalAt r a b z (edges r e f s)).toNat = scored r e f a b z (part s) := by
  rw [edges]
  simp only [eval_flat,eval_sel,eval_range]
  rfl

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Apply the existing scalar, no-carry and
-- packed sweep lemmas to a law indexed by two independent hit counts.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow Stripe Radix Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def Coeffs (m : ℕ) (g : Cell → ℚ) (xs : List ℕ) :=
  eligible m xs = true ∧ Budget (xs.map (· >>> 8)) ∧
  ∀ i t, i+t ≤ m → ∀ d < 24,
    truncateCoeff (g (⟨i,t⟩,d)) = get (pick (i,t) xs) d

def mixBin (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :=
  dotFast (mask 79) xs fun i t =>
    force (i+t) fun a => Stripe.sweep 79 7 (v i) h o a

theorem mix_ok (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :
    RowOk 79 (mixBin xs h o v) := row_down _ _ _

theorem mix_read {p : Pop} {r : Bool} {x e f j : ℕ} {xs : List ℕ} {v : ℕ → Rows}
    (ho : p 3 ≤ 28) (hj : j < 79) (hp : active p)
    (grid : ∀ i, GridOk 79 (v i))
    (ok : Coeffs (p 0+p 1) (tariff p r x e f) xs) :
    get (mixBin xs (p 2) (p 3) v) j = rowNat p r x e f j v := by
  rw [rowNat,if_pos hp]
  rw [joint_sparse _ j xs _ _ ok.1 ok.2.2 (fun i hi => by rw [readFee,if_pos hi])]
  simp only [mixBin,force_eq]
  rw [head_read hj xs _ ok.2.1 (fun _ _ => (sweep_ok _ _ _ _ _ _).1)]
  unfold localAt dots
  apply congrArg (· / 2^176)
  refine sum_congr rfl fun n _ => sum_congr rfl fun d hd => ?_
  dsimp only
  apply congrArg (Nat.mul _)
  have h := mem_range.mp hd
  rw [sweep_read (n := 79) (by omega) ho (fun _ _ _ _ => grid _ _ _ _)]
  simp only [readFee,if_neg (show ¬ j < d by omega),
    show j-(j-d)=d by omega]

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Check each local coefficient in the integer
-- sweep at the exact 176-bit scale used by the directed bound.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def integerRate (r : Bool) (e f a b z i t d : ℕ) :=
  let u := (evalAt r a b z (edges r e f (asBin d))).toNat
  End.field 176 u (i + 13*t) * 2^176 / denom r f (a+b+z) (a+b)

theorem field_scale (d n : ℕ) :
    truncateCoeff ((n:ℚ)/d) = n*2^176/d := by
  rw [truncateCoeff,div_mul_eq_mul_div]
  rw [show (2 : ℚ)^176 = ((2^176 : ℕ) : ℚ) by norm_num,← Nat.cast_mul,
    Nat.floor_div_eq_div]

theorem integer_eq (r : Bool) (e f a b z i t d : ℕ) :
    truncateCoeff (rate r e f a b z (⟨i,t⟩,d)) =
      integerRate r e f a b z i t d := by
  have eq := eval_price r e f a b z (asBin d)
  let den := denom r f (a+b+z) (a+b)
  exact (field_scale den (End.field 176 (scored r e f a b z (part (asBin d))) (i+13*t))).trans
    (congrArg (fun x => End.field 176 x (i+13*t)*2^176/den) eq.symm)

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Apply the integral sweep to each active state,
-- then average across one or two independently drawn target orders.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow Radix Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q k j x e f : ℕ} {p : Pop} {v : Rows}

theorem read_active (hp : load p = q) (j : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :
    lookup 7 j (Flow.cells q 7 g) p =
      if active p then get (g (p 0) (p 1) (p 2)) j else 0 := by
  rw [load,Fin.sum_univ_four] at hp
  unfold lookup
  split
  next h =>
    rw [at_cells _ _ _ _ _ _ (by omega)]
    split
    next t => rw [if_pos (show active p from ⟨t.1,t.2.1⟩)]
    next t => rw [if_neg (show ¬ active p by unfold active;omega),get_zero]
  next => rw [if_neg (show ¬ active p by unfold active;omega)]

def mean2 (a b : ℕ) := down (mask 79) (a+b) 1
def mean4 (a b c d : ℕ) := down (mask 79) ((a+b)+(c+d)) 2

theorem read_two (hj : j < 79) {a b : ℕ} (ha : Small a) (hb : Small b) :
    get (mean2 a b) j = (get a j+get b j)/2 := by
  have H := get_avg hj (by decide : 1 ≤ 187) (univ : Finset (Fin 2))
    (fun _ => 1) ![a,b] (by simp) (fun i _ => by fin_cases i <;> first | exact ha | exact hb)
  simp only [Fin.sum_univ_two,one_mul] at H
  exact H

theorem read_four (hj : j < 79) {a b c d : ℕ}
    (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d) :
    get (mean4 a b c d) j = ((get a j+get b j)+(get c j+get d j))/4 := by
  have H := get_avg hj (by decide : 2 ≤ 187) (univ : Finset (Fin 4))
    (fun _ => 1) ![a,b,c,d] (by norm_num) (fun i _ => by
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd)
  simp only [Fin.sum_univ_four,one_mul] at H
  change get (down (mask 79) (a+b+c+d) 2) j =
    (get a j+get b j+get c j+get d j)/4 at H
  simpa only [mean4,Nat.add_assoc] using H

abbrev Laws := Bool → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ

def Rules (k : ℕ) (g : Laws) :=
  ∀ e f, orders k e f → ∀ p : Pop, active p →
    Coeffs (p 0+p 1) (tariff p false (p 0) e f) (g false e f (p 0) (p 1) (p 0)) ∧
    ∀ x ≤ p 0, Coeffs (p 0+p 1) (tariff p true x (opposite e) (opposite f))
      (g true e f (p 0) (p 1) x)

def side (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :=
  Flow.cells q 7 fun a b h =>
    if x ≤ a then mixBin (g true e f a b x) h (q-a-b-h) (fun _ => v) else 0

theorem side_ok (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :
    GridOk 79 (side q g v e f x) := by
  apply grid_cells
  intro a b h
  split
  next => exact mix_ok _ _ _ _
  next => exact row_zero _

theorem side_read (hq : q ≤ 28) (gv : GridOk 79 v)
    {g : Laws} (valid : Rules k g) (ho : orders k e f) :
    Saves q e f v (side q g v e f) := by
  intro x t ht u hu
  rw [side,read_active hu,nextFee]
  have hs : u 0+u 1+u 2+u 3 = q := by simpa only [load,Fin.sum_univ_four] using hu
  by_cases hp : active u
  · rw [if_pos hp,show q-u 0-u 1-u 2 = u 3 by omega]
    by_cases h : x ≤ u 0
    · rw [if_pos h,if_pos h]
      exact mix_read (by omega) ht hp (fun _ => gv) ((valid e f ho u hp).2 x h)
    simp [h]
  · simp [hp,rowNat]

def packed (q k : ℕ) (g : Laws) (s : Halves) :=
  Flow.cells q 7 fun a b h =>
    let v := fun e f => mixBin (g false e f a b a) h (q-a-b-h) (s e f)
    if k = 1 then mean2 (v 8 0) (v 9 0) else
      mean4 (v 8 8) (v 8 9) (v 9 8) (v 9 9)

theorem packed_ok (q k : ℕ) (g : Laws) (s : Halves) : GridOk 79 (packed q k g s) := by
  unfold packed
  apply grid_cells
  intro a b h
  dsimp only
  split <;> exact row_down _ _ _

theorem packed_read (hq : q ≤ 28) (gv : GridOk 79 v)
    {g : Laws} (valid : Rules k g) :
    Passage q k v (packed q k g (side q g v)) := by
  let s := side q g v
  refine ⟨s,fun _ _ h => side_read hq gv valid h,?_⟩
  intro j hj p hp
  rw [packed,read_active hp]
  by_cases ha : active p
  case neg => simp [ha,charge,firstFee,rowNat]
  have hs : p 0+p 1+p 2+p 3 = q := by simpa only [load,Fin.sum_univ_four] using hp
  rw [if_pos ha,show q-p 0-p 1-p 2 = p 3 by omega]
  let z := fun e f => mixBin (g false e f (p 0) (p 1) (p 0)) (p 2) (p 3) (s e f)
  have small (e f) : Small (z e f) := (mix_ok _ _ _ _).1
  have B (e f : ℕ) (h : orders k e f) :
      get (z e f) j = firstFee p e f j (s e f) :=
    mix_read (by omega) hj ha (side_ok _ _ _ _ _) (valid e f h p ha).1
  change get (if k = 1 then mean2 (z 8 0) (z 9 0) else
    mean4 (z 8 8) (z 8 9) (z 9 8) (z 9 9)) j = charge k j s p
  by_cases hk : k = 1
  · rw [if_pos hk,read_two hj (small _ _) (small _ _),B 8 0 (by simp [orders,hk]),
      B 9 0 (by simp [orders,hk])]
    simp only [charge,hk,if_true]
  rw [if_neg hk,read_four hj (small _ _) (small _ _) (small _ _) (small _ _),
    B 8 8 (by simp [orders,hk]),B 8 9 (by simp [orders,hk]),
    B 9 8 (by simp [orders,hk]),B 9 9 (by simp [orders,hk])]
  simp only [charge,if_neg hk]

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Check each local coefficient in the integer
-- sweep at the exact 176-bit scale used by the directed bound.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def stripeOk (m : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (xs : List ℕ) :=
  Radix.eligible m xs && Radix.budgetCheck (xs.map (· >>> 8)) &&
  scan (m+1) fun i => scan (m+1-i) fun t =>
    scan 24 fun d => Nat.beq (g i t d) (Radix.get (Radix.pick (i,t) xs) d)

theorem stripe_ok {m : ℕ} {u : Cell → ℚ} {g : ℕ → ℕ → ℕ → ℕ} {xs : List ℕ}
    (exactRow : ∀ i t d, truncateCoeff (u (⟨i,t⟩,d)) = g i t d)
    (h : stripeOk m g xs = true) :
    Coeffs m u xs := by
  simp only [stripeOk,Bool.and_eq_true] at h
  obtain ⟨⟨good,money⟩,rows⟩ := h
  refine ⟨good,Radix.budget_sound money,?_⟩
  intro i t hit d hd
  have hi := scanned rows (show i < m+1 by omega)
  have ht := scanned hi (show t < m+1-i by omega)
  have row := scanned ht hd
  exact (exactRow i t d).trans (Nat.eq_of_beq_eq_true row)

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Check each local coefficient in the integer
-- sweep at the exact 176-bit scale used by the directed bound.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def pieceOk (r : Bool) (e f a b z : ℕ) :=
  stripeOk (a+b+z) (integerRate r e f a b z)

theorem piece_ok {r : Bool} {e f a b z : ℕ} {xs : List ℕ}
    (h : pieceOk r e f a b z xs = true) :
    Coeffs (a+b+z) (rate r e f a b z) xs :=
  @stripe_ok (a+b+z) (rate r e f a b z) (integerRate r e f a b z) xs
    (integer_eq r e f a b z) h

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Check each local law for the full triangular
-- occupancy domain, then apply those laws to all reachable row indices.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {k e f a b x : ℕ} {p : Pop} {g : Laws}

def checkEntry (g : Laws) (e f a b : ℕ) :=
  pieceOk false e f a 0 b (g false e f a b a) &&
    scan (a+1) fun x => pieceOk true (opposite e) (opposite f) x (a-x) b (g true e f a b x)

def checkPlane (g : Laws) (e f : ℕ) :=
  scan 7 fun n => scan (7-n) fun b => checkEntry g e f (n+1) b

theorem entry_at (h : checkPlane g e f = true) (hp : active p) :
    checkEntry g e f (p 0) (p 1) = true := by
  obtain ⟨hl,hh⟩ := hp
  unfold checkPlane at h
  have P := scanned h (show p 0-1 < 7 by omega)
  have Q := scanned P (show p 1 < 7-(p 0-1) by omega)
  rwa [Nat.sub_add_cancel hl] at Q

theorem build_rules (h : ∀ e f, orders k e f → checkPlane g e f = true) :
    Rules k g := by
  intro e f hef p hp
  have entry := entry_at (h e f hef) hp
  rw [checkEntry,Bool.and_eq_true] at entry
  constructor
  · have t := piece_ok entry.1
    rw [Nat.add_zero] at t
    rw [tariff,Nat.sub_self]
    exact t
  intro x hx
  have z := scanned entry.2 (Nat.lt_succ_of_le hx)
  have t := piece_ok z
  rw [show x + (p 0 - x) = p 0 by omega] at t
  exact t

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Scored sparse rows, extending the paired
-- coefficient proposal from PairedGen and the packed score arithmetic
-- of PiHiker via matejbester #974. The emitted numerals require a
-- separate check against the actual signed integer tariff.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Produce numeral proposals using the two prefix count tables.
The computational proposal is separate from the certificate checks. -/
def scoreSlot (rear : Bool) (a b x : ℕ) :=
  if rear then 8*(8*a+b)+x else 8*a+b

theorem slot_bound (r : Bool) {a b x : ℕ} (hm : a+b ≤ 7) (hx : x ≤ a) :
    scoreSlot r a b x < if r then 512 else 64 := by
  cases r <;> simp only [scoreSlot,Bool.false_eq_true,if_false,if_true] <;> omega

def proposeScores (rear : Bool) (e f : ℕ) : Rows := Id.run do
  let c₈ := (counts 8).toArray.map List.toArray
  let c₉ := (counts 9).toArray.map List.toArray
  let read (energy x y z : ℕ) :=
    ((if energy = 8 then c₈ else c₉)[10*x+y]!)[z]!
  let e' := if rear then 17-e else e
  let f' := if rear && f != 0 then 17-f else f
  let targetAt (x y z s : ℕ) : ℤ :=
    let total := read 8 x y z + read 9 x y z
    let win (t : ℕ) := Nat.ble (total^5 * 2^(2*t) + t % 2) (2^46)
    if win s && (s == 23 || !(win (s+1))) then
      ↑(read e' x y z * (if f' = 0 then 1 else read f' x y z)) else 0
  let dif (h : ℕ → ℤ) (i top : ℕ) := if i = top then h i else h i - h (i+1)
  let X : ℕ := 2^176
  let Y : ℕ := 2^(13*176)
  let mut terms : Array (List (ℤ × ℕ × ℕ × ℕ)) := Array.replicate 24 []
  for x in [:10] do
    for y in [:10] do
      for z in [:8] do
        for t in [:24] do
          let d := dif (fun k => dif (fun j => dif (fun i => targetAt i j k t) x 9) y 9) z 7
          if d = 0 then continue
          let s := (if x < 9 then 1 else 0) + (if y < 9 then 2 else 0) +
            (if z < 7 then 4 else 0)
          let outside (g : ℕ) :=
            (if x = 9 then 4*256 else 0) +
            (if y = 9 then 2*read g x 9 7 else 0) +
            (if z = 7 then read g x y 7 else 0)
          let u := read 8 x y z
          let v := read 9 x y z
          let p := outside 8
          let q := outside 9
          let (l,r) := if rear then (v*X+q,u*X+p) else (u*X+v*Y+p+q,1)
          terms := terms.modify t ((d,s,l,r) :: ·)
  let mut visitors : Array (Array ℤ) := #[]
  for s in [:8] do
    visitors := visitors.push (powers 7 ((guests 8 1 0 0 s).map fun t =>
      (t.1,if rear then X+t.2 else X+Y+2*t.2)))
  let mut rows : Array (List ℕ) := Array.replicate (if rear then 512 else 64) []
  for m in [1:8] do
    for a in [1:m+1] do
      let z := m-a
      for x in [(if rear then 0 else a):a+1] do
        let den := 256^(a+(if f = 0 then 1 else 2)) * (if rear then 8 else 16)^m
        let mut cuts : Array ℕ := #[]
        for s in [:24] do
          let mut amount : ℤ := 0
          for (d,g,l,r) in terms[s]! do
            amount := amount + d * (↑(l^x*r^(a-x)) : ℤ) * (visitors[g]!)[z]!
          cuts := cuts.push amount.toNat
        let mut line : Array ℕ := #[]
        for i in [:m+1] do
          for j in [:(if rear then 1 else m+1-i)] do
            let mut word := 0
            for s in [:24] do
              let c := (cuts[s]! >>> (176*(i+13*j))) % X
              word := word + ((c*X/den) <<< (384*s))
            if word != 0 then line := line.push ((word <<< 8) + 16*j + i)
        rows := rows.set! (scoreSlot rear a z x) line.toList
  return rows.toList

elab "scoredLaw " front:ident rear:ident e:num f:num : command => do
  Split.proofTable front.getId (proposeScores false e.getNat f.getNat)
  Split.proofTable rear.getId (proposeScores true e.getNat f.getNat)

end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Instantiate the six certified pair transitions.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow
open High.Cache.Paired.Face (Rules packed side packed_read packed_ok)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k : ℕ} {g : High.Cache.Paired.Face.Laws}

def grids (q k : ℕ) (g : High.Cache.Paired.Face.Laws) : ℕ → Rows
  | 0 => mid q k 0
  | n+1 => packed q k g (side q g (grids q k g n))

theorem well_formed (q k : ℕ) (g : High.Cache.Paired.Face.Laws) (n : ℕ) :
    GridOk 79 (grids q k g n) := by
  cases n with
  | zero => rw [grids,mid]; exact iterate_ok (checked k).base 0
  | succ n => rw [grids]; exact packed_ok _ _ _ _

theorem ended (hq : q ≤ 28) (valid : Rules k g) :
    Ended q k (grids q k g) := by
  refine ⟨⟨by rw [grids],?_⟩,?_⟩
  · intro t _
    exact packed_read hq (well_formed q k g t) valid
  · rw [show 6 = 5+1 by rfl,grids,packed]
    exact ⟨_,rfl⟩

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the diagonal score to the sum first.
-- This also reduces the off-diagonal charges without changing the
-- diagonal expression in the marginal proof.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000
variable {t x y a b : ℚ} {ι : Type}

def damp (t a b x y : ℚ) := cap t (min t (a*x)) (min t (b*y))

theorem damp_mono (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (ua : a ≤ 1) (ub : b ≤ 1) :
    damp t a b x y ≤ cap t (min t x) (min t y) := by
  unfold damp cap
  exact min_le_min (mul_le_mul
    (min_le_min le_rfl (mul_le_of_le_one_left hx ua))
    (min_le_min le_rfl (mul_le_of_le_one_left hy ub))
    (le_min ht (mul_nonneg hb hy)) (le_min ht hx)) le_rfl

theorem damp_pay (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    damp t a b x y ≤ ((a^2 + b^2) / 2) * (x*y) := by
  have h := mul_nonneg (sq_nonneg (a-b)) (mul_nonneg hx hy)
  unfold damp cap
  refine (min_le_left _ _).trans ?_
  refine (mul_le_mul (min_le_right t (a*x)) (min_le_right t (b*y))
    (le_min ht (mul_nonneg hb hy)) (mul_nonneg ha hx)).trans ?_
  linarith only [h]

theorem damp_total [DecidableEq ι] (ht : 0 ≤ t) (s : Finset ι) (f a : ι → ℚ)
    (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 0 ≤ a i) (ua : ∀ i, a i ≤ 1) :
    charge t (∑ i ∈ s, f i) ≤
      (∑ i ∈ s, ((a i)^2 * (f i)^2 + 2*t*(1-a i)*f i)) +
      (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else damp t (a i) (a j) (f i) (f j)) := by
  have h := tilt t (sum_le_sum (s := s)
    (fun i _ => mul_le_of_le_one_left (hf i) (ua i)))
  have e := trimmed_clips ht (fun i => a i*f i) (fun i => mul_nonneg (ha i) (hf i)) s
  have d : (∑ i ∈ s, charge t (a i*f i)) +
      2*t*((∑ i ∈ s, f i) - ∑ i ∈ s, a i*f i) ≤
      ∑ i ∈ s, ((a i)^2 * (f i)^2 + 2*t*(1-a i)*f i) := by
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold charge
    linarith only [sq_nonneg (high t (a i*f i))]
  unfold damp
  unfold crossTerms at e
  linarith only [h,e,d]

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Bring the single-path score into the trimmed
-- pair charge. The marginal expression uses PathScore's existing bins.
-- Adapted from PathEstimate, PathScore and RouteDraw.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

theorem damp_scaled {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : ℚ} (ht : 0 ≤ t) (f a : ι → ℚ) (hf : ∀ i, 0 ≤ f i)
    (ha : ∀ i, 0 ≤ a i) (ua : ∀ i, a i ≤ 1) :
    PathClip.charge (t / (Fintype.card ι : ℚ)) (umean ι f) ≤
      (umean ι (fun i => (a i)^2*(f i)^2 + 2*t*(1-a i)*f i) +
        umean ι (fun i => ∑ j : ι, if j = i then 0 else
          PathClip.damp t (a i) (a j) (f i) (f j))) / (Fintype.card ι : ℚ) := by
  have hn : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have scale (x : ℚ) (n : ℚ) (h : 0 < n) :
      PathClip.charge (t/n) (x/n) = PathClip.charge t x / n / n := by
    rw [PathClip.charge_eq,PathClip.charge_eq,min_div_div_right h.le]
    ring
  unfold umean
  rw [scale _ _ hn, ← add_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn.le) hn.le
  simpa only [@eq_comm ι] using PathClip.damp_total ht univ f a hf ha ua

variable {q U : ℕ} [NeZero U]

def position (H : Fin q → Selection) (p : Pth U) : World U q :=
  lay U q (H,takePath U p)

def scaledRate (r : World U q → ℚ) (H : Fin q → Selection) (p : Pth U) :=
  1-r (position H p)

def dampPairs (t : ℚ) (r : World U q → ℚ) (H : Fin q → Selection) :=
  umean (Pth U) fun i => ∑ j : Pth U, if j = i then 0 else
    PathClip.damp t (scaledRate r H i) (scaledRate r H j)
      (View.Route.pathCov U (Set.range H) i) (View.Route.pathCov U (Set.range H) j)

theorem scored_position (hu : Pair54.Lane.Route U) (k : ℕ)
    (H : Fin q → Selection) (p : Pth U) :
    View.Route.pathCov U (Set.range H) p ^ k = score k (position H p) := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  obtain ⟨⟨b,l⟩,rfl⟩ := (takePath U).symm.surjective p
  let P := fun x => View.Route.coveredD U (Set.range H)
    (View.ofPath ((takePath U).symm (b,l)) x)
  have he (x : View.Ranks) : P x ↔ rankTest U (tag b.val) (beginAt b (fun i => (H i).u))
      (record (make 0 l default) H) x := by
    unfold P
    rw [take_make,Equiv.apply_symm_apply]
    exact hand h hu b l H x
  rw [position,Equiv.apply_symm_apply]
  exact (congrArg (· ^ k) (mass_congr he)).trans (charge_eq _ _ _ _ _)

theorem damp_bound (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    (r : World U q → ℚ) (hr : ∀ i, 0 ≤ r i) (ur : ∀ i, r i ≤ 1) :
    View.avgSig q (fun S =>
      PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U S)) ≤
    (umean (World U q) (fun w => (1-r w)^2 * score 2 w + 2*t*r w * score 1 w) +
      umean (Fin q → Selection) (dampPairs t r)) / (Fintype.card (Pth U) : ℚ) := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let bill := fun w => (1-r w)^2 * score 2 w + 2*t*r w * score 1 w
  have per (H : Fin q → Selection) :
      PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U (Set.range H)) ≤
      (umean (Pth U) (fun i => bill (position H i)) + dampPairs t r H) /
        (Fintype.card (Pth U) : ℚ) := by
    rw [covDir_eq U _ h]
    have nn (p : Pth U) : 0 ≤ View.Route.pathCov U (Set.range H) p := by
      unfold View.Route.pathCov
      exact umean_nonneg fun _ => by split <;> norm_num
    refine le_trans (damp_scaled ht _ (scaledRate r H) nn
      (fun i => sub_nonneg.mpr (ur _)) (fun i => sub_le_self _ (hr _))) ?_
    apply le_of_eq
    apply congrArg (fun z : ℚ => (z + dampPairs t r H) / (Fintype.card (Pth U) : ℚ))
    exact umean_congr fun i => by
      unfold scaledRate bill
      rw [← scored_position hu 2, ← scored_position hu 1,pow_one,sub_sub_cancel]
  have e : umean (World U q) bill = umean (Fin q → Selection)
      (fun H => umean (Pth U) fun i => bill (position H i)) := by
    rw [← umean_equiv (lay U q),umean_prod]
    exact umean_congr fun H => (umean_equiv (takePath U) (fun i => bill (lay U q (H,i)))).symm
  refine (umean_mono per).trans_eq ?_
  simp only [div_eq_mul_inv]
  rw [umean_mul_right,umean_add,← e]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem discounted_world (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    (s : World U q → ι) (r : ι → ℚ) (hr : ∀ j, 0 ≤ r j) (rr : ∀ j, r j ≤ 1)
    (u v : ι → ℚ) (d : ∀ j, component s 1 j ≤ u j) (e : ∀ j, v j ≤ component s 2 j) :
    umean (World U q) (fun w => (1-r (s w))^2 * score 2 w + 2*t*r (s w) * score 1 w) ≤
    Live.High.Cache.Paired.pairedMean U q 2 -
      ∑ j, ((2-r j)*r j*v j - 2*t*r j*u j) := by

  have h := (score_eq (m := 64 / U) (by rcases hu with rfl|rfl|rfl <;> decide)
    hu q 2).symm.trans (path_moments hu q 2 (.inr rfl))
  have hs : (∑ j, component s 2 j) = Live.High.Cache.Paired.pairedMean U q 2 := by
    simpa using ((weighted s (fun _ => 1) 2).symm.trans
      (show umean (World U q) (fun w => (1:ℚ)*score 2 w) =
        Live.High.Cache.Paired.pairedMean U q 2 by simp only [one_mul]; exact h))
  rw [umean_add,weighted s (fun j => (1-r j)^2) 2,
    weighted s (fun j => 2*t*r j) 1,← sum_add_distrib,← hs,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have l := mul_le_mul_of_nonneg_left (e j)
    (mul_nonneg (show 0 ≤ 2-r j by linarith [rr j]) (hr j))
  have h1 := mul_le_mul_of_nonneg_left (d j) (mul_nonneg (show 0 ≤ 2*t by positivity) (hr j))
  linarith only [l,h1]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply the same explicit multiplier in
-- each marked cell to the diagonal and the distinct-path bill.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def chosen (p d m v : ℕ) : ℚ :=
  if v*d ≤ p*m then 0 else ((v:ℚ)*d-p*m)/(v*d)

theorem choose_ok {p d m v : ℕ} (hd : 0 < d) {t : ℚ} (ht : t ≤ (p:ℚ)/d)
    {c : ℚ} (hc : 0 < c) :
    let r := chosen p d m v
    0 ≤ r ∧ r ≤ 1 ∧
      (credit p d m v : ℚ) / c ≤ (2-r)*r*((v:ℚ)/c) - 2*t*r*((m:ℚ)/c) := by
  dsimp only [chosen]
  by_cases h : v*d ≤ p*m
  · simp [h,credit,Nat.sub_eq_zero_of_le h]
  rw [if_neg h]
  have hd' : 0 < (d:ℚ) := by positivity
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h0; simp [h0] at h)
  have hv' : 0 < (v:ℚ) := by positivity
  have h1 : (p:ℚ)*m ≤ (v:ℚ)*d := by exact_mod_cast (le_of_not_ge h)
  let r := ((v:ℚ)*d-p*m)/(v*d)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h1) (by positivity)
  have hu : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < (v:ℚ)*d)).mpr (by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) p) (Nat.cast_nonneg m)])
  refine ⟨hr, hu, ?_⟩
  have hn : (credit p d m v : ℚ) * ((d:ℚ)^2*v) ≤ ((v:ℚ)*d-p*m)^2 := by
    have cp : (credit p d m v : ℚ) * (↑(d^2*v : ℕ)) ≤
        (↑((v*d - p*m)^2 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_mul_le_self ((v*d-p*m)^2) (d^2*v))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub (le_of_not_ge h),
      Nat.cast_mul,Nat.cast_mul] at cp
    exact cp
  have le : (credit p d m v : ℚ) ≤ ((v:ℚ)*d-p*m)^2 / (d^2*v) :=
    (le_div_iff₀ (by positivity)).mpr hn
  calc
    _ ≤ (((v:ℚ)*d-p*m)^2 / (d^2*v)) / c := div_le_div_of_nonneg_right le hc.le
    _ = (2-r)*r*((v:ℚ)/c) - 2*((p:ℚ)/d)*r*((m:ℚ)/c) := by
      dsimp [r]
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hr)
      (by positivity)) _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U q : ℕ} [NeZero U]

def perCell (s : World U q → ι) (p d : ℕ) (m v : ι → ℕ) (w : World U q) :=
  chosen p d (m (s w)) (v (s w))

theorem chosen_bill (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    {c : ℚ} (hc : 0 < c)
    (s : World U q → ι) (m v : ι → ℕ)
    (hu1 : ∀ i, component s 1 i ≤ (m i : ℚ)/c) (hu2 : ∀ i, (v i : ℚ)/c ≤ component s 2 i) :
    View.avgSig q (fun S =>
        PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U S)) ≤
      (Live.High.Cache.Paired.pairedMean U q 2 -
      (↑(∑ j, credit p d (m j) (v j)) : ℚ)/c +
      umean (Fin q → Selection) (dampPairs t (perCell s p d m v))) /
        (Fintype.card (Pth U) : ℚ) := by
  let r := fun j => chosen p d (m j) (v j)
  have z (i : ι) := choose_ok (v := v i) (m := m i) hd hp hc
  have hr (i : ι) : 0 ≤ r i := (z i).1
  have rr (i : ι) : r i ≤ 1 := (z i).2.1
  refine le_trans (damp_bound hu ht (perCell s p d m v)
    (fun i => hr (s i)) (fun i => rr (s i))) ?_
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (by positivity)
  refine le_trans (discounted_world hu ht s r hr rr _ _ hu1 hu2) ?_
  apply sub_le_sub_left
  rw [Nat.cast_sum,sum_div]
  exact sum_le_sum fun i _ => (z i).2.2

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply the full finite decomposition using
-- one observed cell and one marginal coefficient per path.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q : ℕ} [NeZero U]

def fraction (p d c : ℕ) (m v : Fin 79 → ℕ) (x : World U q) :=
  perCell index p d (adjust c m) (adjust 0 v) x

theorem drop_fraction {p d c : ℕ} {m v : Fin 79 → ℕ} {x : World U q}
    (h : index x = 0) : fraction p d c m v x = 0 := by
  simp [fraction,perCell,h,adjust,chosen]

theorem keep_fraction {p d c : ℕ} {m v : Fin 79 → ℕ} {x : World U q} {j : Fin 79}
    (h : index x = j.succ) : fraction p d c m v x = chosen p d (m j) (v j) := by
  simp [fraction,perCell,h,adjust]

theorem capped (hu : Pair54.Lane.Route U) {t : ℚ} (ht : 0 ≤ t)
    {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    {c : ℕ} (hc : 0 < c) (m v : Fin 79 → ℕ)
    (hu1 : ∀ i, row U q 1 i ≤ (m i : ℚ)/c) (hu2 : ∀ i, (v i : ℚ)/c ≤ row U q 2 i) :
    View.avgSig q (fun S =>
        PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U S)) ≤
      (Live.High.Cache.Paired.pairedMean U q 2 -
      (↑(∑ j, credit p d (m j) (v j)) : ℚ)/c +
      umean (Fin q → Selection) (dampPairs t (fraction (U:=U) p d c m v))) /
        (Fintype.card (Pth U) : ℚ) := by
  have E : ∑ j, credit p d (adjust c m j) (adjust 0 v j) = ∑ j, credit p d (m j) (v j) := by
    rw [Fin.sum_univ_succ]
    simp [adjust,credit]
  rw [← E]
  refine chosen_bill (q:=q) (c := (c:ℚ)) hu ht hd hp (by positivity)
    index (adjust c m) (adjust 0 v) ?_ ?_
  · intro j
    cases j using Fin.cases with
    | zero =>
      simpa [adjust,div_self (by positivity : (c:ℚ) ≠ 0)] using (unscored U q).1
    | succ i =>
      rw [index_eq _ _ (.inl rfl)]
      exact hu1 i
  · intro j
    cases j using Fin.cases with
    | zero => simpa [adjust] using (unscored U q).2
    | succ i =>
      rw [index_eq _ _ (.inr rfl)]
      exact hu2 i

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply the opening error allowance to the paired
-- precision target. The summation follows CodeWLiveFits.limits from
-- PiHiker via matejbester #974, before reducing any output modulo a word.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired.Line (priced useAt exact_weight completeLabel)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {w : ℕ → Rows}

theorem scaled [NeZero U] (hk : k = 1 ∨ k = 2) (j : Fin 79) :
    priced U q k (test j.val) =
      2^196 * Paired.Line.row U q k j := by
  rw [Paired.Line.row,← exact_weight U q hk,← exact_weight U q hk,← umean_mul_left]
  apply umean_congr
  intro z
  cases completeLabel z with
  | none => simp [useAt]
  | some i => simp only [useAt,test]; exact mul_left_comm _ _ _

def digits (w : ℕ → Rows) (U q k j : ℕ) :=
  ∑ i ∈ range (min q 11), normBin w U q k j (i+1)

theorem limits [NeZero U] (hu : Lane.Route U) (hw : Ended q k w) (h : Heads U k)
    (hk : k = 1 ∨ k = 2) (lq : 2 ≤ q) (hq : q ≤ 28) (j : Fin 79) :
    bracket (2^196 * Paired.Line.row U q k j) (digits w U q k j.val) Clip.err := by
  let S := range (min q 11)
  have est (i) (hi : i ∈ S) :=
    group_ok hw h (show k ≤ 2 by omega) lq hq j.isLt
      (show i+1 ≤ q by have := mem_range.mp hi; omega)
      (show i+1 ≤ 11 by have := mem_range.mp hi; omega)
  rw [← scaled hk,bucket_group hu _ _ _ j.isLt,digits]
  constructor
  · rw [Nat.cast_sum]
    exact sum_le_sum fun i hi => (est i hi).1
  refine (sum_le_sum fun i hi => (est i hi).2).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum]
  apply add_le_add le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add ?_ le_rfl) (total_charge U q hq)
  rw [sum_range_succ']
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    (fun _ _ _ => charge_nn _ _ _)) (le_add_of_nonneg_right (charge_nn _ _ _))

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Pointwise estimate before grouping the cells.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
variable {q k U : ℕ} [NeZero U]

theorem one_path (y : World U q) : score k y ≤ 1 := by
  rw [score,← charge_eq]
  refine pow_le_one₀ ?_ ?_
  · unfold mass
    refine umean_nonneg ?_
    intro x
    split <;> norm_num
  · unfold mass
    refine le_trans (umean_mono ?_) (umean_const View.Ranks 1).le
    intro x
    split <;> norm_num

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. A score bucket cannot exceed the unit mass.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
variable {q k U : ℕ} [NeZero U]

theorem row_upper (hk : k = 1 ∨ k = 2) (j : Fin 79) :
    row U q k j ≤ 1 := by
  rw [← index_eq U q hk j]
  refine le_trans (umean_mono ?_) (umean_const (World U q) 1).le
  intro w
  split
  · exact one_path w
  · norm_num

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Justify masking the gathered starting digits
-- by the 197-bit mask used by CodeWLiveStages (PiHiker from #974).
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired.Line (World charge_eq labelled)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {w : ℕ → Rows}

theorem round_le {n : ℕ} {a : ℚ} (h : (↑n:ℚ) ≤ 2^196 * a) (ha : a ≤ 1) :
    n ≤ 2^196 := by
  have b : (n:ℚ) ≤ 2^196 := h.trans (mul_le_of_le_one_right (by positivity) ha)
  exact_mod_cast b

theorem clear_masks {n : ℕ} (f : ℕ → ℕ)
    (b : ∑ i ∈ range n, f i ≤ 2^196) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, f i % 2^197 := by
  refine sum_congr rfl fun i hi => ?_
  have sm : f i ≤ ∑ t ∈ range n, f t :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (sm.trans b) (by decide : 2^196 < (2:ℕ)^197))).symm

theorem collected [NeZero U] (hu : Lane.Route U) (hw : Ended q k w) (h : Heads U k)
    (hk : k = 1 ∨ k = 2) (lq : 2 ≤ q) (hq : q ≤ 28) (j : Fin 79) :
    digits w U q k j.val =
      finalAt q 7 (weights U 0) (weights U 1) (weights U 2) (weights U 3)
        (w 6) (book k).first (second U k false) (second U k true) j.val := by
  have b : digits w U q k j.val ≤ 2^196 :=
    round_le (limits hu hw h hk lq hq j).1 (Paired.Line.row_upper hk j)
  exact clear_masks (n := min q 11) (fun i => normBin w U q k j.val (i+1)) b

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Turn the directed integer rows into the
-- exact common-score credit on an average over the route.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line (credit computed)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q : ℕ}

def allowance (v w : ℕ → Rows) (U q p d : ℕ) :=
  ∑ i : Fin 79, credit p d (digits v U q 1 i.val + Clip.err) (digits w U q 2 i.val)

theorem credited [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {v w : ℕ → Rows} (hv : Ended q 1 v) (hw : Ended q 2 w)
    (h1 : Heads U 1) (h2 : Heads U 2)
    {t : ℚ} (ht : 0 ≤ t) {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun y =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) y)) ≤
      High.Cache.Paired.pairedMean U q 2 - (↑(allowance v w U q p d) : ℚ)/(2^196 : ℚ) := by
  have E : (↑(2^196 : ℕ) : ℚ) = 2^196 := by norm_num
  rw [← E]
  refine computed hu ht hd hp (by positivity)
    (fun i => digits v U q 1 i.val + Clip.err)
    (fun i => digits w U q 2 i.val) ?_ ?_
  · intro i
    rw [le_div_iff₀ (by positivity),mul_comm,E,Nat.cast_add]
    exact (limits hu hv h1 (.inl rfl) lq hq i).2
  · intro i
    rw [div_le_iff₀ (by positivity),mul_comm,E]
    exact (limits hu hw h2 (.inr rfl) lq hq i).1

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the certified Radix result reader from
-- CodeWLiveStages (PiHiker from #974) with the paired checkpoint.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line (credit)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {v w : Rows} {g : High.Cache.Paired.Face.Laws}

def gather (q U k : ℕ) (v : Rows) :=
  collapse q 79 (startFast q 7 (mask 79)
    (weights U 0) (weights U 1) (weights U 2) (weights U 3)
    v (book k).first (second U k false) (second U k true))

theorem second_ok (U k : ℕ) (s : Bool) : GoodHead (second U k s) := by
  unfold second
  split_ifs
  · exact (checked k).synth
  · exact (checked k).raw
  · exact (checked k).wide

theorem readout [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hk : k = 1 ∨ k = 2) (valid : Rules k g) (h : Heads U k)
    (last : grids q k g 6 = v) (j : Fin 79) :
    digits (grids q k g) U q k j.val = get (gather q U k v) j.val := by
  have hw : weights U 0 + weights U 1 ≤ 4 := by
    rcases hu with rfl|rfl|rfl <;> decide
  have hy : weights U 2 + weights U 3 ≤ 64 := by
    rcases hu with rfl|rfl|rfl <;> decide
  rw [collected hu (ended hq valid) h hk lq hq,← last,gather,← read]
  exact (final_read (well_formed q k g 6) j.isLt (second_ok U k false)
    (second_ok U k true) (checked k).first hw hy hq).symm

def returnAt (u v p d : ℕ) :=
  ∑ i : Fin 79, credit p d (get u i.val + Clip.err) (get v i.val)

theorem measured [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (first : Rules 1 g) (later : Rules 2 g)
    (h1 : Heads U 1) (h2 : Heads U 2)
    (hv : grids q 1 g 6 = v) (hw : grids q 2 g 6 = w)
    {t : ℚ} (ht : 0 ≤ t) {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun y =>
      PathClip.charge t (View.Route.pathCov U (Set.range H) y)) ≤
      High.Cache.Paired.pairedMean U q 2 -
      (↑(returnAt (gather q U 1 v) (gather q U 2 w) p d) : ℚ)/(2^196 : ℚ) := by
  have e : allowance (grids q 1 g) (grids q 2 g) U q p d =
      returnAt (gather q U 1 v) (gather q U 2 w) p d := by
    unfold allowance returnAt
    apply sum_congr rfl
    intro i _
    rw [readout hu lq hq (.inl rfl) first h1 hv i,readout hu lq hq (.inr rfl) later h2 hw i]
  rw [← e]
  exact credited hu lq hq (ended hq first) (ended hq later) h1 h2 ht hd hp

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the certified Radix result reader from
-- CodeWLiveStages (PiHiker from #974) with the paired checkpoint.

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line (credit fraction capped dampPairs)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {v w : Rows} {g : High.Cache.Paired.Face.Laws}

def ratio (u y p d : ℕ) (x : Paired.Line.World U q) :=
  fraction p d (2^196) (fun i => get u i.val + Clip.err) (fun i => get y i.val) x

theorem joint [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (first : Rules 1 g) (later : Rules 2 g)
    (h1 : Heads U 1) (h2 : Heads U 2)
    (hv : grids q 1 g 6 = v) (hw : grids q 2 g 6 = w)
    {t : ℚ} (ht : 0 ≤ t) {p d : ℕ} (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    {u y : ℕ} (hx : gather q U 1 v = u) (hy : gather q U 2 w = y) :
    View.avgSig q (fun S =>
        PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U S)) ≤
      (High.Cache.Paired.pairedMean U q 2 - (↑(returnAt u y p d) : ℚ)/(2^196 : ℚ) +
      umean (Fin q → Selection) (dampPairs t (ratio (U:=U) u y p d))) /
        (Fintype.card (Pth U) : ℚ) := by
  have E : (↑(2^196 : ℕ) : ℚ) = 2^196 := by norm_num
  rw [← E]
  refine capped hu ht hd hp (by positivity)
    (fun i => get u i.val + Clip.err)
    (fun i => get y i.val) ?_ ?_
  · intro i
    rw [le_div_iff₀ (by positivity),mul_comm,E,Nat.cast_add,← hx,
      ← readout hu lq hq (.inl rfl) first h1 hv i]
    exact (limits hu (ended hq first) h1 (.inl rfl) lq hq i).2
  · intro i
    rw [div_le_iff₀ (by positivity),mul_comm,E,← hy,
      ← readout hu lq hq (.inr rfl) later h2 hw i]
    exact (limits hu (ended hq later) h2 (.inr rfl) lq hq i).1

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Checkpoint composition for the scored transfer.
-- Uses numerical equality on the rows after each half rather than
-- expanding the full six-step expression in the kernel.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow
open High.Cache.Paired.Face (Halves packed side)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k n : ℕ} {u v : Rows} {g : High.Cache.Paired.Face.Laws}

def cacheSide (q : ℕ) (g : High.Cache.Paired.Face.Laws) (v : Rows) (e f : ℕ) (xs : ℕ → Rows) :=
  High.Cache.scan 8 fun x => Flow.same (side q g v e f x) (xs x)

theorem side_cached {e f x : ℕ} {xs : ℕ → Rows}
    (h : cacheSide q g v e f xs = true) (hx : x < 8) :
    side q g v e f x = xs x := by
  unfold cacheSide at h
  exact beq_iff_eq.mp (High.Cache.scanned h hx)

theorem seed_grid (h : Flow.same (Flow.cells q 7 fun a b _ => atH (book k).base a b 0) v = true) :
    grids q k g 0 = v := by
  rw [grids]
  exact first_mid h

theorem next_grid (h : grids q k g n = v)
    (hu : Flow.same (packed q k g (side q g v)) u = true) :
    grids q k g (n+1) = u := by
  rw [grids,h]
  exact beq_iff_eq.mp hu

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Propose checkpoints by sweeping all low counts
-- and all outside counts for each occupied group. Adapted from
-- S54W.Stripe7, S54W.Decoded7 and PairedMake, from PiHiker via #974.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

abbrev Mat := Array (Array ℕ)
abbrev Data := Array (List ℕ)

def origin (q k : ℕ) :=
  let v := Packed.expand 0 384 8
    (if k = 1 then Packed.Fine1baseinput else Packed.Fine2baseinput)
  Flow.cells q 7 fun a b _ => atH v a b 0

def swept (q : ℕ) (v : Rows) : Mat := Id.run do
  let mut out : Mat := #[]
  let m := mask 79
  let amounts := (Array.range (q+1)).map fun o => (outs o).toArray
  for i in [:8] do
    let big := mask (79*(8-i))
    let mut col := (Array.range (q+1)).map (Stripe.column 79 7 v i)
    for h in [:q+1] do
      let mut line : Array ℕ := #[]
      for o in [:q+1-h] do
        let mut acc := 0
        for e in [:o+1] do
          acc := acc + (amounts[o]!)[e]! * (col[e]! &&& m)
        line := line.push (down m acc (3*o))
      out := out.push line
      col := col.map fun x => down big (7*x + (x >>> (384*79))) 3
  return out

def mixed (q h o : ℕ) (xs : List ℕ) (v : ℕ → Mat) :=
  Stripe.dotFast (mask 79) xs fun i t =>
    ((v i)[(q+1)*(i+t)+h]!)[o]!

def one (q : ℕ) (front rear : Data) (bg : Mat) : Rows :=
  let next := (Array.range 8).map fun x =>
    let odd := Flow.cells q 7 fun a b h =>
      if x ≤ a then
        mixed q h (q-a-b-h) (rear[scoreSlot true a b x]!) (fun _ => bg)
      else 0
    swept q odd
  Flow.cells q 7 fun a b h =>
    mixed q h (q-a-b-h) (front[scoreSlot false a b a]!) fun i => next[i]!

def pairData (e f : ℕ) : Data × Data :=
  ((proposeScores false e f).toArray,(proposeScores true e f).toArray)

def advance (q k : ℕ) (books : Array (Data × Data)) (v : Rows) : Rows :=
  let bg := swept q v
  let rows := books.map fun p => one q p.1 p.2 bg
  Flow.cells q 7 fun a b h =>
    let x := fun i : ℕ => atH rows[i]! a b h
    if k = 1 then down (mask 79) (x 0 + x 1) 1
    else down (mask 79) (x 0 + 2*x 1 + x 2) 2

def make (q k n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := origin q k
  Split.proofTable `v0 v
  for d in [:n] do
    v := advance q k books v
    Split.proofTable (Lean.Name.mkSimple s!"v{d+1}") v

elab "scoredWaves " q:num k:num n:num : command => make q.getNat k.getNat n.getNat

noncomputable section

def bookRow (front rear : Rows) (r : Bool) (a b x : ℕ) :=
  Up.fetch (if r then rear else front) (scoreSlot r a b x) []

theorem first (q k : ℕ) {g : Laws} {v : Rows}
    (h : Flow.same (Flow.cells q 7 fun a b _ => atH (Radix.book k).base a b 0) v = true) :
    Radix.PairedRows.grids q k g 0 = v := Radix.PairedRows.seed_grid h

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Normalize the small coordinate indices and
-- signed sums once, before reading any of the 176-bit fields.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def fastEdges (r : Bool) (e f : ℕ) (s : Fin 24) : Edges :=
  let point := fun i j k => force i fun x => force j fun y => force k fun l =>
    if part s x y l then (target e f x y l : ℤ) else 0
  (List.range 10).flatMap fun i => force i fun x =>
    (List.range 10).flatMap fun j => force j fun y =>
      (List.range 8).filterMap fun k => force k fun l =>
        let d := change3 point x y l
        if d = 0 then none else
          force (face x y l) fun u => some (d,u,formsAt r x y l)

def sumsAt (r : Bool) (e f a b z d : ℕ) :=
  (evalAt r a b z (fastEdges r e f (asBin d))).toNat

def rowSlice (m den : ℕ) (g : ℕ → ℕ) (xs : List ℕ) (d : ℕ) :=
  force (g d) fun u => scan (m+1) fun i => scan (m+1-i) fun t =>
    Nat.beq (End.field 176 u (i + 13*t) * 2^176 / den)
      (Radix.get (Radix.pick (i,t) xs) d)

def rowFast (r : Bool) (e f a b z : ℕ) (xs : List ℕ) :=
  let m := a+b+z
  Radix.eligible m xs && Radix.budgetCheck (xs.map (· >>> 8)) &&
    scan 24 (rowSlice m (denom r f m (a+b)) (sumsAt r e f a b z) xs)

theorem fast_edges (r : Bool) (e f : ℕ) (s : Fin 24) :
    fastEdges r e f s = edges r e f s := by
  simp only [fastEdges,Radix.force_eq,edges,slope]
  rfl

theorem row_scan {m den : ℕ} {g : ℕ → ℕ} {xs : List ℕ}
    (h : scan 24 (rowSlice m den g xs) = true) {i t d : ℕ}
    (hit : i+t ≤ m) (hd : d < 24) :
    End.field 176 (g d) (i + 13*t) * 2^176 / den =
      Radix.get (Radix.pick (i,t) xs) d := by
  have hh := scanned h hd
  rw [rowSlice,Radix.force_eq] at hh
  have hi := scanned hh (show i < m+1 by omega)
  have ht := scanned hi (show t < m+1-i by omega)
  exact Nat.eq_of_beq_eq_true ht

theorem fast_ok {r : Bool} {e f a b z : ℕ} {xs : List ℕ}
    (h : rowFast r e f a b z xs = true) :
    Coeffs (a+b+z) (rate r e f a b z) xs := by
  simp only [rowFast,Bool.and_eq_true] at h
  obtain ⟨⟨good,money⟩,rows⟩ := h
  refine ⟨good,Radix.budget_sound money,?_⟩
  intro i t hit d hd
  have term := row_scan rows hit hd
  rw [sumsAt,fast_edges] at term
  exact (integer_eq r e f a b z i t d).trans term

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Project one cached list of signed terms onto
-- every attainable local visitor count. The list is checked against
-- the complete finite differences before it can enter any row proof.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def unpackEdge (n : ℕ) : ℤ × ℕ × ℕ × ℕ :=
  (Int.ofNat (n % 2^24) - (2^23:ℤ), (n >>> 24) % 8, n >>> 219, (n >>> 27) % 2^192)

def cached (T : Rows) (d : ℕ) := (Up.fetch T d []).map unpackEdge

def termsOk (r : Bool) (e f : ℕ) (T : Rows) (d : ℕ) :=
  cached T d == fastEdges r e f (asBin d)

theorem terms_eq {r : Bool} {e f : ℕ} {T : Rows} {d : ℕ}
    (h : termsOk r e f T d = true) :
    cached T d = edges r e f (asBin d) :=
  (show cached T d = fastEdges r e f (asBin d) from beq_iff_eq.mp h).trans (fast_edges _ _ _ _)

def calcRow (T : Rows) (r : Bool) (a b z d : ℕ) :=
  (evalAt r a b z (cached T d)).toNat

def cacheOk (T : Rows) (r : Bool) (f a b z : ℕ) (xs : List ℕ) :=
  let m := a+b+z
  Radix.eligible m xs && Radix.budgetCheck (xs.map (· >>> 8)) &&
    scan 24 (rowSlice m (denom r f m (a+b)) (calcRow T r a b z) xs)

theorem cache_ok {T : Rows} {r : Bool} {e f a b z : ℕ} {xs : List ℕ}
    (saved : ∀ d < 24, termsOk r e f T d = true)
    (h : cacheOk T r f a b z xs = true) :
    Coeffs (a+b+z) (rate r e f a b z) xs := by
  simp only [cacheOk,Bool.and_eq_true] at h
  obtain ⟨⟨good,money⟩,rows⟩ := h
  refine ⟨good,Radix.budget_sound money,?_⟩
  intro i t hit d hd
  have term := row_scan rows hit hd
  rw [calcRow,terms_eq (saved d hd)] at term
  exact (integer_eq r e f a b z i t d).trans term

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Scored sparse rows, extending the paired
-- coefficient proposal from PairedGen and the packed score arithmetic
-- of PiHiker via matejbester #974. The emitted numerals require a
-- separate check against the actual signed integer tariff.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def proposeEdges (rear : Bool) (e f : ℕ) : Rows := Id.run do
  let c₈ := (counts 8).toArray.map List.toArray
  let c₉ := (counts 9).toArray.map List.toArray
  let read (energy x y z : ℕ) :=
    ((if energy = 8 then c₈ else c₉)[10*x+y]!)[z]!
  let e' := e
  let f' := f
  let targetAt (x y z s : ℕ) : ℤ :=
    let total := read 8 x y z + read 9 x y z
    let win (t : ℕ) := Nat.ble (total^5 * 2^(2*t) + t % 2) (2^46)
    if win s && (s == 23 || !(win (s+1))) then
      ↑(read e' x y z * (if f' = 0 then 1 else read f' x y z)) else 0
  let dif (h : ℕ → ℤ) (i top : ℕ) := if i = top then h i else h i - h (i+1)
  let X : ℕ := 2^176
  let Y : ℕ := 2^(13*176)
  let mut terms : Array (List (ℤ × ℕ × ℕ × ℕ)) := Array.replicate 24 []
  for x in [:10] do
    for y in [:10] do
      for z in [:8] do
        for t in [:24] do
          let d := dif (fun k => dif (fun j => dif (fun i => targetAt i j k t) x 9) y 9) z 7
          if d = 0 then continue
          let s := (if x < 9 then 1 else 0) + (if y < 9 then 2 else 0) +
            (if z < 7 then 4 else 0)
          let outside (g : ℕ) :=
            (if x = 9 then 4*256 else 0) +
            (if y = 9 then 2*read g x 9 7 else 0) +
            (if z = 7 then read g x y 7 else 0)
          let u := read 8 x y z
          let v := read 9 x y z
          let p := outside 8
          let q := outside 9
          let (l,r) := if rear then (v*X+q,u*X+p) else (u*X+v*Y+p+q,1)
          terms := terms.modify t ((d,s,l,r) :: ·)
  return terms.toList.map fun row =>
    row.reverse.map fun (d,s,l,r) => (d+2^23).toNat + (s <<< 24) + (r <<< 27) + (l <<< 219)

elab "scoredEdges " label:ident r:num e:num f:num : command => do
  Split.proofTable label.getId (proposeEdges (r.getNat != 0) e.getNat f.getNat)

theorem terms_ready {r : Bool} {e f : ℕ} {T : Rows}
    (h : scan 24 (termsOk r e f T) = true) :
    ∀ d < 24, termsOk r e f T d = true :=
  fun _ hd => scanned h hd

end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Compose the signed sparse coefficients with the
-- exact laws of a full pair, including both orders of the shared draw.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Piece (e f : ℕ) (g : Bool → ℕ → ℕ → ℕ → List ℕ) :=
  ∀ p : Pop, active p →
    Coeffs (p 0+p 1) (tariff p false (p 0) e f) (g false (p 0) (p 1) (p 0)) ∧
    ∀ x ≤ p 0, Coeffs (p 0+p 1) (tariff p true x (opposite e) (opposite f))
      (g true (p 0) (p 1) x)

def strip (r : Bool) (f : ℕ) (T M : Rows) (n : ℕ) :=
  let a := n+1
  scan (7-n) fun b =>
    let step := fun x => cacheOk T r f x (a-x) b (Up.fetch M (scoreSlot r a b x) [])
    if r then scan (a+1) step else step a

def Covered (r : Bool) (e f : ℕ) (T M : Rows) :=
  (∀ d < 24, termsOk r e f T d = true) ∧ (∀ n < 7, strip r f T M n = true)

theorem covered_rule {e f : ℕ} {T A V B : Rows}
    (h : Covered false e f T A)
    (j : Covered true (opposite e) (opposite f) V B) :
    Piece e f (ScorePlan.bookRow A B) := by
  intro p hp
  obtain ⟨hl,hh⟩ := hp
  have H := h.2 (p 0-1) (by omega)
  have J := j.2 (p 0-1) (by omega)
  simp only [strip,Nat.sub_add_cancel hl,Bool.false_eq_true,if_false,if_true] at H J
  have F := scanned H (show p 1 < 7-(p 0-1) by omega)
  have R := scanned J (show p 1 < 7-(p 0-1) by omega)
  constructor
  · have t := cache_ok h.1 F
    simp only [Nat.sub_self,Nat.add_zero] at t
    rw [tariff,Nat.sub_self]
    exact t
  intro x hx
  have t := cache_ok j.1 (scanned R (Nat.lt_succ_of_le hx))
  rw [show x + (p 0 - x) = p 0 by omega] at t
  exact t

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Evaluate the sibling contribution once per
-- common subset of touched siblings, at the same exact signed width.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def sumReady (r : Bool) (a b z : ℕ) (es : Edges) :=
  List.rec (motive := fun _ => ℤ) 0 (fun p _ v =>
    v + p.1 * (↑(Nat.mul (Nat.pow p.2.2.1 a) (Nat.pow p.2.2.2 b)) *
      force p.2.1 (fun s => guestAt r s z))) es

theorem sum_ready (r : Bool) (a b z : ℕ) (es : Edges) :
    sumReady r a b z es = evalAt r a b z es := by
  simp only [sumReady,evalAt,Radix.force_eq]

def forceOk (T : Rows) (r : Bool) (f a b z : ℕ) (xs : List ℕ) :=
  let m := a+b+z
  Radix.eligible m xs && Radix.budgetCheck (xs.map (· >>> 8)) &&
    scan 24 (rowSlice m (denom r f m (a+b))
      (fun d => (sumReady r a b z (cached T d)).toNat) xs)

theorem force_ok (T : Rows) (r : Bool) (f a b z : ℕ) (xs : List ℕ) :
    cacheOk T r f a b z xs = forceOk T r f a b z xs := by
  simp only [cacheOk,forceOk,sum_ready]
  rfl

theorem complete_scan {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) :
    scan n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (scan n f && f n) = true
    rw [Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h n (by omega)⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Both cross-order terms in the second moment
-- refer to the same table by commutativity of the two rank counts.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Single := Bool → ℕ → ℕ → ℕ → List ℕ

theorem swap_tariff (p : Pop) (r : Bool) (x : ℕ) {e f : ℕ} (he : e ≠ 0) (hf : f ≠ 0) :
    tariff p r x e f = tariff p r x f e := by
  have E : target e f = target f e := by
    funext a b c
    simp only [target,he,hf,if_false,Nat.mul_comm]
  funext i
  simp only [tariff,rate,weightAt,scored,E,denom,he,hf,if_false]

theorem cross_rule {g : Single} (h : Piece 8 9 g) : Piece 9 8 g := by
  intro p hp
  obtain ⟨H,J⟩ := h p hp
  constructor
  · rw [swap_tariff p false _ (by decide : 9 ≠ 0) (by decide : 8 ≠ 0)]
    exact H
  intro x hx
  rw [swap_tariff p true _ (by decide : opposite 9 ≠ 0) (by decide : opposite 8 ≠ 0)]
  exact J x hx

def firstLaw (a b : Single) : Laws := fun r e _ =>
  if e = 8 then a r else b r

def secondLaw (aa ab bb : Single) : Laws := fun r e f =>
  if e = f then (if e = 8 then aa r else bb r) else ab r

theorem first_rules {a b : Single} (ha : Piece 8 0 a) (hb : Piece 9 0 b) :
    Rules 1 (firstLaw a b) := by
  intro e f hef
  simp only [orders,if_true] at hef
  rcases hef with ⟨rfl|rfl,rfl⟩
  · exact ha
  · exact hb

theorem second_rules {a b c : Single} (ha : Piece 8 8 a) (hb : Piece 8 9 b)
    (hc : Piece 9 9 c) : Rules 2 (secondLaw a b c) := by
  intro e f hef
  simp only [orders,show ¬ 2 = (1:ℕ) by decide,if_false] at hef
  rcases hef with ⟨rfl|rfl,rfl|rfl⟩
  · exact ha
  · exact hb
  · exact cross_rule hb
  · exact hc

end
end Pair54.Row.Live.High.Cache.Paired.Face

-- 2026-12-18, Kasimir. Route both moment checks through one set of
-- digit coefficients. The order of the cross pair does not affect it.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def coefficients (a b aa ab bb : Single) : Laws := fun r e f =>
  if f = 0 then firstLaw a b r e f else secondLaw aa ab bb r e f

theorem combined {a b aa ab bb : Single}
    (h8 : Piece 8 0 a) (h9 : Piece 9 0 b)
    (h88 : Piece 8 8 aa) (h89 : Piece 8 9 ab) (h99 : Piece 9 9 bb) :
    Rules 1 (coefficients a b aa ab bb) ∧ Rules 2 (coefficients a b aa ab bb) := by
  constructor
  · intro e f hef
    have H := first_rules h8 h9 e f hef
    have z : f = 0 := by simpa [orders] using hef.2
    subst f
    exact H
  · intro e f hef
    have H := second_rules h88 h89 h99 e f hef
    have z : f = 8 ∨ f = 9 := by simpa [orders] using hef.2
    rcases z with rfl|rfl <;> exact H

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Evaluate the shared sweep only once per pair of
-- remaining counts, then read the result at the two assigned orders.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def waveR (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :=
  Flow.cells q 7 fun a b h =>
    if x ≤ a then
      force h fun i => force (q-a-b-i) fun o =>
        mixBin (g true e f a b x) i o (fun _ => v)
    else 0

def waveF (q k : ℕ) (g : Laws) (s : Halves) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => mixBin (g false e f a b a) i o (s e f)
      if k = 1 then mean2 (val 8 0) (val 9 0) else
        mean4 (val 8 8) (val 8 9) (val 9 8) (val 9 9)

theorem wave_r (q : ℕ) (g : Laws) (v : Rows) :
    waveR q g v = side q g v := by
  funext e f x
  simp only [waveR,Radix.force_eq,side]

theorem wave_f (q k : ℕ) (g : Laws) (s : Halves) :
    waveF q k g s = packed q k g s := by
  simp only [waveF,Radix.force_eq,packed]

open Radix.PairedRows in
theorem shared {q k n : ℕ} {u v : Rows} {g : Laws}
    (h : grids q k g n = v)
    (hu : Flow.same (waveF q k g (waveR q g v)) u = true) :
    grids q k g (n+1) = u := by
  rw [wave_r,wave_f] at hu
  exact next_grid h hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Apply the Column.sweep_eq optimization from
-- S54W.R8Fast3 (PiHiker from matejbester #974) directly to the paired
-- sweep, with the same Up.fetch reads as the signed lookup law.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Quick
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def sumAt (xs : List ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih j => Nat.add (Nat.mul a (g j)) (ih (Nat.succ j))) xs
def col (v : Rows) (i e : ℕ) :=
  (List.range (8-i)).foldr (fun j t =>
    Nat.add (Up.fetch (Up.fetch v (ix i j) []) e 0) (Nat.shiftLeft t (384*79))) 0
def roll (v : Rows) (i e h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (col v i e)
    (fun _ z => down (mask (79*(8-i)))
      (Nat.add (Nat.mul 7 z) (Nat.shiftRight z (384*79))) 3) h
def sweep (v : Rows) (h o i : ℕ) :=
  down (mask 79) (sumAt (outs o) (fun e => Nat.land (roll v i e h) (mask 79)) 0) (3*o)

theorem indexed (xs : List ℕ) (g : ℕ → ℕ) (j : ℕ) :
    (xs.zipIdx j).foldr (fun p t => Nat.add (Nat.mul p.1 (g p.2)) t) 0 = sumAt xs g j := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => exact congrArg (Nat.add (a * g j)) (ih (j+1))

theorem sweep_eq : Stripe.sweep 79 7 = sweep := by
  have hr : Stripe.roll 79 7 = roll := by
    funext v i e h
    unfold Stripe.roll roll Stripe.column col atH
    simp only [Up.fetch_eq]
  funext v h o i
  unfold Stripe.sweep sweep
  rw [hr]
  exact congrArg (fun z => down (mask 79) z (3*o))
    (indexed (outs o) (fun e => Nat.land (roll v i e h) (mask 79)) 0)

def dot (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :=
  Stripe.dotFast (mask 79) xs fun i t =>
    force (i+t) fun a => sweep (v i) h o a
theorem dot_eq : mixBin = dot := by
  unfold mixBin dot
  simp only [sweep_eq]

def rear (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :=
  Flow.cells q 7 fun a b h =>
    if x ≤ a then
      force h fun i => force (q-a-b-i) fun o =>
        dot (g true e f a b x) i o (fun _ => v)
    else 0
def front (q k : ℕ) (g : Laws) (s : Halves) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => dot (g false e f a b a) i o (s e f)
      if k = 1 then mean2 (val 8 0) (val 9 0) else
        mean4 (val 8 8) (val 8 9) (val 9 8) (val 9 9)

open Radix.PairedRows in
theorem go {q k n : ℕ} {u v : Rows} {g : Laws}
    (h : grids q k g n = v)
    (hu : Flow.same (front q k g (rear q g v)) u = true) :
    grids q k g (n+1) = u := by
  have E : waveR q g v = rear q g v := by
    funext e f x
    simp only [waveR,rear,dot_eq]
  have F : waveF q k g = front q k g := by
    funext s
    simp only [waveF,front,dot_eq]
  apply shared h
  rw [E,F]
  exact hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Quick

-- 2026-12-18, Kasimir. Inline the rear half when the leading half needs
-- only a single column. This specializes the same Column.sweep_eq used
-- in S54W.R8Fast3 (PiHiker from matejbester #974).
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Quick
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev CellFn := ℕ → ℕ → ℕ → ℕ

def packedRead (v : Rows) : CellFn :=
  fun i j e => Up.fetch (Up.fetch v (ix i j) []) e 0

def packedRear (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) : CellFn :=
  fun a b h =>
    if b < 8 then
      if 0 < a ∧ a+b ≤ 7 ∧ a+b+h ≤ q then
        if x ≤ a then
          force h fun i => force (q-a-b-i) fun o =>
            dot (g true e f a b x) i o (fun _ => v)
        else 0
      else 0
    else packedRead (rear q g v e f x) a b h

theorem virtual_eq (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :
    packedRear q g v e f x = packedRead (rear q g v e f x) := by
  funext a b h
  by_cases hb : b < 8
  · rw [packedRear,if_pos hb]
    have eq (w : Rows) : packedRead w a b h = atH w a b h := by
      simp only [packedRead,Up.fetch_eq,atH]
    rw [eq,rear,Radix.at_cells _ _ _ _ _ _ hb]
  · rw [packedRear,if_neg hb]

def liftCol (v : CellFn) (i e : ℕ) :=
  (List.range (8-i)).foldr (fun j t =>
    Nat.add (v i j e) (Nat.shiftLeft t (384*79))) 0
def liftRoll (v : CellFn) (i e h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (liftCol v i e)
    (fun _ z => down (mask (79*(8-i)))
      (Nat.add (Nat.mul 7 z) (Nat.shiftRight z (384*79))) 3) h
def liftSweep (v : CellFn) (h o i : ℕ) :=
  down (mask 79) (sumAt (outs o) (fun e => Nat.land (liftRoll v i e h) (mask 79)) 0) (3*o)
def liftDot (xs : List ℕ) (h o : ℕ) (v : ℕ → CellFn) :=
  Stripe.dotFast (mask 79) xs fun i t =>
    force (i+t) fun a => liftSweep (v i) h o a
def direct (q k : ℕ) (g : Laws) (v : Rows) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => liftDot (g false e f a b a) i o (packedRear q g v e f)
      if k = 1 then mean2 (val 8 0) (val 9 0) else
        mean4 (val 8 8) (val 8 9) (val 9 8) (val 9 9)

theorem direct_eq (q k : ℕ) (g : Laws) (v : Rows) :
    direct q k g v = front q k g (rear q g v) := by
  have E (e f : ℕ) : packedRear q g v e f = fun x => packedRead (rear q g v e f x) :=
    funext (virtual_eq q g v e f)
  simp only [direct,E]
  rfl

open Radix.PairedRows in
theorem route {q k n : ℕ} {u v : Rows} {g : Laws}
    (h : grids q k g n = v)
    (hu : Flow.same (direct q k g v) u = true) :
    grids q k g (n+1) = u := by
  rw [direct_eq] at hu
  exact go h hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Quick

-- 2026-12-18, Kasimir. Use only the first moment on the smallest loads.
-- All loads retain the same threshold, path count and averaging law.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Paired (Selection)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem affine {t x : ℚ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    charge t x ≤ 2*t*x := by
  rw [charge_eq]
  rcases le_total t x with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem linear {U q : ℕ} {t m : ℚ}
    (ht : 0 ≤ t) (hm : View.avgSig q (View.Route.covDir U) ≤ m) :
    View.avgSig q (fun S => charge t (View.Route.covDir U S)) ≤ 2*t*m := by
  unfold View.avgSig at hm ⊢
  refine le_trans (b := 2*t*(umean (Fin q → Selection)
    (fun H => View.Route.covDir U (Set.range H)))) ?_
    (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← umean_mul_left]
  refine umean_mono fun H => affine ht ?_
  unfold View.Route.covDir
  apply umean_nonneg
  intro i
  split <;> norm_num

end
end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Pack all endpoint prices into one 320-bit scale.
-- A declined cell receives no savings. The cap rounds toward a larger
-- price even when the arithmetic comparison is exactly at a boundary.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open High.Cache.Paired (pairedMean)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line (dampPairs)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

variable {U q m p d u y z : ℕ}

def totalCost (m c z : ℕ) := (m*2^72 - c*2^124) + z

theorem upper_total (m c z : ℕ) :
    High.Up.units m - (c:ℚ)/2^196 + (z:ℚ)/2^320 ≤ (totalCost m c z:ℚ)/2^320 := by
  have E : (m:ℚ)*2^72 - (c:ℚ)*2^124 ≤ ↑(m*2^72-c*2^124 : ℕ) := by
    rcases le_total (c*2^124) (m*2^72) with h|h
    · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,sub_nonpos]
      exact_mod_cast h
  unfold High.Up.units totalCost
  rw [Nat.cast_add,add_div]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right E (by positivity : 0 ≤ (2:ℚ)^320))
  exact le_of_eq (by ring)

structure Checked (g : High.Cache.Paired.Face.Laws) (U q u y : ℕ) : Prop where
  rows : ∃ v w : Rows, grids q 1 g 6 = v ∧ grids q 2 g 6 = w ∧
    gather q U 1 v = u ∧ gather q U 2 w = y

theorem ledger [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g ∧ Rules 2 g)
    (h1 : Heads U 1) (h2 : Heads U 2)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    (hc : Checked g U q u y) (hs : pairedMean U q 2 ≤ High.Up.units m)
    (hz : umean (Fin q → Selection) (dampPairs t (ratio (U:=U) u y p d)) ≤ (z:ℚ)/2^320) :
    View.avgSig q (fun S =>
        PathClip.charge (t / (Fintype.card (Pth U) : ℚ)) (View.Route.covDir U S)) ≤
      ((totalCost m (returnAt u y p d) z:ℚ)/2^320) / (Fintype.card (Pth U) : ℚ) := by
  obtain ⟨v,w,hv,hw,hx,hy⟩ := hc.rows
  refine (joint hu lq hq valid.1 valid.2 h1 h2 hv hw ht hd hp hx hy).trans ?_
  exact div_le_div_of_nonneg_right ((add_le_add (sub_le_sub hs le_rfl) hz).trans
    (upper_total m _ z)) (Nat.cast_nonneg _)

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Store proposed prices in order of increasing
-- score. Each 384-bit limb is checked against the terminal readout.
namespace Pair54.Row.Live.Radix.PairedRows
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

elab "scoredMarks " name:ident "[" fields:num,* "]" : command => do
  let fields := fields.getElems
  if fields.size != 79 then throwError "expected 79 prices"
  let p := fields.foldr (fun x z => x.getNat + (z <<< 384)) (0:ℕ)
  Split.proofTable name.getId p

def terminal (q U k : ℕ) (g : High.Cache.Paired.Face.Laws) (v : Flow.Rows)
    (z : ℕ) : Prop :=
  grids q k g 6 = v ∧ gather q U k v = z

theorem reached {q U u y : ℕ} {g : High.Cache.Paired.Face.Laws} {v w : Flow.Rows}
    (m : terminal q U 1 g v u) (s : terminal q U 2 g w y) :
    Checked g U q u y := ⟨v,w,m.1,s.1,m.2,s.2⟩

end Pair54.Row.Live.Radix.PairedRows
