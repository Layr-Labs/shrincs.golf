-- Modified 2026-12-18 by Kasimir. Retain the laws used by the paired route.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWLiveTransform
set_option debug.skipKernelTC true

section
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW (Pth roundL umean umean_congr umean_equiv umean_const)
open Lane
noncomputable section
namespace CDF
abbrev Box := Fin 4 → Nat
def grid (U : Nat) (s : Bool) (r : Fin 15) :=
  if r.val = 0 then Head0.ranks else if U = 16 then
    (if s then Split.ranks1 else Split.ranks0) else Head1.ranks
def size (U : Nat) (s : Bool) (r : Fin 15) : Box :=
  if r.val = 0 then ![6,8,10,10] else if U = 16 then
    (if s then ![7,8,9,7] else ![8,8,9,7]) else ![9,9,8,5]

theorem good (U : Nat) (s : Bool) (r : Fin 15) (hr : r.val < 2) :
    Grid (book U s r.val) (grid U s r) (size U s r 0) (size U s r 1)
      (size U s r 2) (size U s r 3) := by
  have h := heads U s
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact h.1
  · have g := h.2
    unfold grid size
    simp only [Fin.val_one, Nat.one_ne_zero, if_false]
    split_ifs at g ⊢ <;> exact g
end CDF
end
end Pair54.Row
end

/-! Four-dimensional cumulative rank tables and sibling exclusions
for the two head rounds. Coordinates use strict upper thresholds. -/
namespace Pair54.Row.Live.Head
open ShrincsGolfCandidate.CodeW Finset Function Flow Poly
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {r : Fin 15}

theorem four (hr : r.val < 2) : roundL r.val = 4 := if_pos hr

theorem read_rank (U : ℕ) (s : Bool) (hr : r.val < 2) (u : Grid)
    (hu : ∀ i : Fin 4, u i.val < CDF.size U s r i) :
    ranksBelow U s r u = CDF.read (CDF.grid U s r) (u 0) (u 1) (u 2) (u 3) := by
  have p := CDF.prob hr (CDF.good U s r hr) (hu 0) (hu 1) (hu 2) (hu 3)
  rw [umean,(sizes hr).1,Nat.cast_ofNat] at p
  apply Nat.cast_injective (R := ℚ)
  refine Eq.trans ?_ ((div_left_inj' (by norm_num : (512:ℚ) ≠ 0)).mp p)
  rw [ranksBelow,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  have e : (∀ j < roundL r.val, digit U s r x j + 1 ≤ u j) ↔
      digit U s r x 0 < u 0 ∧ digit U s r x 1 < u 1 ∧ digit U s r x 2 < u 2 ∧
        digit U s r x 3 < u 3 := by
    rw [four hr]
    exact ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩,
      by rintro ⟨h0,h1,h2,h3⟩ j hj; interval_cases j <;> assumption⟩
  simp only [CDF.event,e]; simp

def cap (U : ℕ) (s : Bool) (r : Fin 15) : Grid :=
  fun i => CDF.size U s r (Fin.ofNat 4 i) - 1

theorem size_pos (U : ℕ) (s : Bool) (r : Fin 15) (i : Fin 4) :
    0 < CDF.size U s r i := by
  unfold CDF.size
  split_ifs <;> fin_cases i <;> decide

theorem cap_size (U : ℕ) (s : Bool) (r : Fin 15) (i : Fin 4) :
    cap U s r i.val < CDF.size U s r i := by
  have e : Fin.ofNat 4 i.val = i := by fin_cases i <;> rfl
  rw [cap,e]
  exact Nat.sub_lt (size_pos U s r i) (by decide)

def readAt (U : ℕ) (s : Bool) (r : Fin 15) (u : Grid) :=
  CDF.read (CDF.grid U s r) (u 0) (u 1) (u 2) (u 3)

theorem tight (U : ℕ) (s : Bool) (hr : r.val < 2) :
    let C := cap U s r
    readAt U s r C = 512 ∧
    ∀ j : Fin 4, readAt U s r (update C j.val (C j.val - 1)) < 512 := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;>
    by_cases h : U = 16 <;> cases s <;>
    unfold cap <;> simp only [readAt,CDF.size,CDF.grid,h,Fin.val_zero,Fin.val_one,if_true,Nat.one_ne_zero,if_false] <;> decide +kernel

theorem edge_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (j : ℕ) (hj : j < 4) :
    edge U s r j = cap U s r j := by
  let C := cap U s r
  have h := tight U s hr
  have mem (u : Grid) (hu : ∀ i : Fin 4, u i.val < CDF.size U s r i) :
      readAt U s r u = 512 ↔ ∀ i < 4, edge U s r i ≤ u i := by
    rw [readAt,← read_rank U s hr u hu,ranksBelow]
    conv_lhs => rhs; rw [← (sizes hr).1,← card_univ]
    rw [card_filter_eq_iff]
    simp only [mem_univ,true_implies,four hr,edge,Finset.sup_le_iff]
    exact ⟨fun h i hi x => h x i hi,fun h x i hi => h i hi x⟩
  have bound := (mem C (cap_size U s r)).mp h.1
  refine le_antisymm (bound j hj) (le_of_not_gt fun bad => ?_)
  apply (h.2 ⟨j,hj⟩).ne
  apply (mem _ ?_).mpr
  · intro i hi
    by_cases e : i = j
    · subst i; simp only [update_self]; omega
    · rw [update_of_ne e]; exact bound _ hi
  · intro i
    apply lt_of_le_of_lt _ (cap_size U s r i)
    by_cases e : i.val = j
    · rw [e,update_self]; exact Nat.sub_le _ _
    · rw [update_of_ne e]

/- Fold over the subsets of a mask, and within each selected mask
fold over its leaves. Only the sum of omitted child markers matters. -/
def token (r : Fin 15) (x : ℕ) :=
  if x = 0 then base^24 else if x % Mean.ml (r.val+1) = 0 then base^288 else 1

theorem away_sum (hr : r.val < 2) (T : Finset ℕ) :
    linear (away r T) = ∑ x ∈ (range 16) \ T, token r x := by
  let f (x : ℕ) (j : Fin 4) := if x ∉ T ∧ Mean.nt r.val 0 0 x = j then 1 else 0
  have e (j : Fin 4) : away r T j = ∑ x ∈ range 16, f x j := by
    rw [away,card_filter]
    change (∑ x : Fin (if r.val < 14 then 2^roundL r.val else 1), f x.val j) = _
    rw [Fin.sum_univ_eq_sum_range (fun x => f x j),if_pos (show r.val < 14 by omega),four hr]
    rfl
  rw [linear,e,e,e,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,
    show (range 16) \ T = (range 16).filter (· ∉ T) by ext; simp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [f,token,Mean.nt,Nat.zero_mod,Matrix.cons_val_zero]
  split_ifs <;> simp_all

def leaves (J : Finset ℕ) := (List.range 16).filter fun x =>
  decide (x ∈ J.biUnion (sibling (origin 0)))

theorem sibling_eq (hr : r.val < 2) : sibling (origin r) = sibling (origin 0) := by
  funext j
  ext x
  unfold sibling; rw [mem_filter,mem_filter]; simp only [four hr,origin]; rfl

theorem leaves_eq (J : Finset ℕ) : (leaves J).toFinset = J.biUnion (sibling (origin 0)) := by
  ext x
  simp only [leaves,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact mem_range.mp (mem_filter.mp hj).1

def remove (r : Fin 15) (b : ℕ) : List ℕ → ℕ → ℤ
  | [], z => ↑(Nat.pow z b)
  | x::xs, z => remove r b xs z - force (z - token r x) (remove r b xs)

theorem remove_eq (r : Fin 15) (b : ℕ) (xs : List ℕ) (nd : xs.Nodup) (z : ℕ) :
    remove r b xs z =
      ∑ T ∈ xs.toFinset.powerset, (-1:ℤ)^T.card * ↑((z - ∑ x ∈ T,token r x)^b) := by
  induction xs generalizing z with
  | nil => simp [remove,Nat.pow_eq]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have h : x ∉ xs.toFinset := by simpa
    rw [remove,Radix.force_eq,List.toFinset_cons,sum_powerset_insert h,ih hn,ih hn,
      sub_eq_add_neg,← sum_neg_distrib]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun T hT => ?_
    have ht : x ∉ T := fun e => h (mem_powerset.mp hT e)
    rw [sum_insert ht,card_insert_of_notMem ht,pow_succ,mul_neg_one,neg_mul,Nat.sub_sub]

def total (r : Fin 15) := ((List.range 16).map (token r)).sum

def guest (r : Fin 15) (b : ℕ) (K : Finset ℕ) :=
  force (total r) (remove r b (leaves K))

theorem guest_eq (hr : r.val < 2) (b : ℕ) (K : Finset ℕ) :
    guest r b K = ∑ T ∈ (K.biUnion (sibling (origin r))).powerset,
      (-1:ℤ)^T.card * (linear (away r T):ℤ)^b := by
  have E : total r = ∑ x ∈ range 16, token r x := by
    rw [total,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rw [guest,Radix.force_eq,remove_eq _ _ (leaves K) (List.nodup_range.filter _),leaves_eq,
    sibling_eq hr,E]
  refine sum_congr rfl fun T ht => ?_
  have h : T ⊆ range 16 := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_powerset.mp ht hx)
    exact (mem_filter.mp hj).1
  rw [away_sum hr,← sum_sdiff h, Nat.add_sub_cancel, Nat.cast_pow]

def masks (S : Finset ℕ) : List ℕ := (List.range 4).filter (· ∈ S)
def subs (g : Finset ℕ → ℤ) : List ℕ → Finset ℕ → ℤ
  | [], S => g S
  | i::is, S => subs g is S + subs g is (insert i S)

theorem subs_eq (g : Finset ℕ → ℤ) (xs : List ℕ) (nd : xs.Nodup) (S : Finset ℕ) :
    subs g xs S = ∑ K ∈ xs.toFinset.powerset, g (K ∪ S) := by
  induction xs generalizing S with
  | nil => simp [subs]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have h : x ∉ xs.toFinset := by simpa
    rw [subs,List.toFinset_cons,sum_powerset_insert h,ih hn,ih hn]
    simp only [insert_union,union_insert]

def visitor (r : Fin 15) (b : ℕ) (J : Finset ℕ) :=
  subs (fun K => (-1:ℤ)^K.card * guest r b K) (masks J) ∅

theorem visitor_eq (hr : r.val < 2) (b : ℕ) {J : Finset ℕ} (hj : J ⊆ range 4) :
    visitor r b J = visitorZ r J b := by
  have e : (masks J).toFinset = J := by
    ext x; simp [masks]; exact fun h => mem_range.mp (hj h)
  rw [visitor,subs_eq _ (masks J) (List.nodup_range.filter _),e,visitorZ]
  simp only [union_empty,guest_eq hr]

/- Four nontrivial common-prefix lengths and the target itself. -/
def depth (x : ℕ) := if x = 0 then 4 else if x = 1 then 3 else
  if x < 4 then 2 else if x < 8 then 1 else 0

theorem depth_ok {x : ℕ} (hx : x < 16) {j : ℕ} (hj : j < 4) :
    (agr 4 j 0 x ∧ agr 4 (j+1) 0 x ↔ j < depth x) ∧
    (agr 4 j 0 x ∧ ¬agr 4 (j+1) 0 x ↔ j = depth x) := by
  interval_cases j <;> interval_cases x <;> decide

def pay (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (w : Grid) (j : ℕ) :=
  if j ∈ J then 0 else
    readAt U s r (fun i => if i < j then w i else cap U s r i)

theorem owner_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (w : Grid)
    (hw : ∀ i < 4, w i ≤ cap U s r i) (x : Branch r) :
    ownerWeight U s (origin r) x w =
      pay U s r (restricted (edge U s r) w 4) w (depth x.val) := by
  have hx : x.val < 16 := by
    have := branch_lt (show r.val < 14 by omega) x
    exact lt_of_lt_of_eq this (by rw [four hr]; rfl)
  have ex : x.val ∈ forbidden U s (origin r) w ↔
      depth x.val ∈ restricted (edge U s r) w 4 := by
    generalize x.val = y at hx ⊢
    rw [forbidden,four hr,mem_biUnion]
    have rule (j : ℕ) (hj : j < 4) : y ∈ sibling (origin r) j ↔ j = depth y := by
      rw [sibling,mem_filter,mem_range,show (origin r).val = 0 from rfl,four hr,and_iff_right (show y < 2^4 from hx)]
      exact (depth_ok hx hj).2
    constructor
    · rintro ⟨j,hj,h⟩
      rwa [← (rule j (mem_range.mp (mem_filter.mp hj).1)).mp h]
    · exact fun h => ⟨_,h,(rule _ (mem_range.mp (mem_filter.mp h).1)).mpr rfl⟩
  rw [ownerWeight,pay]
  simp only [ex]
  split
  · rfl
  have e (i : ℕ) (hi : i < 4) :
      prefixGrid U s (origin r) x w i = if i < depth x.val then w i else cap U s r i := by
    rw [prefixGrid,edge_eq _ _ hr _ hi]
    simp only [origin,four hr,(depth_ok hx hi).1]
  rw [read_rank _ _ hr _ (fun i => by
    rw [e _ i.isLt]
    split
    · exact lt_of_le_of_lt (hw _ i.isLt) (cap_size U s r i)
    · exact cap_size U s r i)]
  simp only [readAt,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]

def price (r : Fin 15) (g : ℕ → ℕ) :=
  let v := if r.val = 0 then 2 else 1
  g 4 * base^24 + (v * g 0 + (v-1)*g 1) * base^288 +
    ((8-v)*g 0 + (5-v)*g 1 + 2*g 2 + g 3)

theorem price_eq (hr : r.val < 2) (g : ℕ → ℕ) :
    (∑ x ∈ range 16, g (depth x) * token r x) = price r g := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;>
    simp only [sum_range_succ,sum_range_zero,depth,token,Mean.ml,price,Fin.val_zero,Fin.val_one] <;>
    norm_num <;> ring

theorem own_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (w : Grid)
    (hw : ∀ i < 4, w i ≤ cap U s r i) :
    linear (Poly.own U s r w) =
      price r (pay U s r (restricted (edge U s r) w 4) w) := by
  let g := pay U s r (restricted (edge U s r) w 4) w
  let f (j : Fin 4) (x : ℕ) := if Mean.nt r.val 0 0 x = j then g (depth x) else 0
  have e (j : Fin 4) : Poly.own U s r w j = ∑ x ∈ range 16, f j x := by
    simp only [Poly.own,owner_eq U s hr w hw]
    change (∑ x : Fin (if r.val < 14 then 2^roundL r.val else 1), f j x.val) = _
    rw [Fin.sum_univ_eq_sum_range (f j),if_pos (show r.val < 14 by omega),four hr]
    rfl
  rw [linear,e,e,e,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← price_eq hr]
  refine sum_congr rfl fun x _ => ?_
  simp only [f,g,token,Mean.nt,Nat.zero_mod,Matrix.cons_val_zero]
  split_ifs <;> simp_all

def D (n i : ℕ) (f : ℕ → ℤ) := if i = n then f i else f i - force (Nat.add i 1) f
def wgt (k n : ℕ) := force n fun n =>
  if n = 0 then (0 : ℤ)
  else ↑(Nat.shiftLeft (Nat.pow n k) (Nat.mul 164 (score n)))

def gridW (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  wgt k (CDF.read (CDF.grid U s r) x y z l)

def diff (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  let c := cap U s r
  D (c 0) x fun i => D (c 1) y fun j =>
    D (c 2) z fun t => D (c 3) l (gridW U s r k i j t)

def loop : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => loop n f + f n

def axis (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → ℤ) :=
  force (c i) fun n => if i ∈ J then loop n f else f n

def quad (x y z l : ℕ) : Grid :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else l

def line (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  price r (pay U s r J (quad x y z l))

/- Keep the two signs apart through the four differences. Incrementing
   a coordinate reverses the sign on that branch. Equal contributions
   cancel before raising the owner polynomial to a power. -/
def dn (n i : ℕ) (f : ℕ → Bool → ℕ) (b : Bool) :=
  if Nat.beq i n then f i b else
    Nat.add (f i b) (force (Nat.add i 1) fun j => f j (!b))
def weightN (k n : ℕ) := force n fun n =>
  if Nat.beq n 0 then 0 else Nat.shiftLeft (Nat.pow n k) (Nat.mul 164 (score n))
def valueN (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  weightN k (CDF.read (CDF.grid U s r) x y z l)
def di (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  let c := cap U s r
  dn (c 0) x fun i => dn (c 1) y fun j =>
    dn (c 2) z fun t => dn (c 3) l fun u b =>
      if b then valueN U s r k i j t u else 0
def piece (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) (x y z l : ℕ) :=
  let f := di U s r k x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else ((f true:ℤ) - ↑(f false)) * ↑(Nat.pow (line U s r J x y z l) a)

def owner (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) :=
  let c := cap U s r
  axis J c 3 fun l => axis J c 2 fun z =>
    axis J c 1 fun y => axis J c 0 fun x => piece U s r a k J x y z l

def result (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  subs (fun J => owner U s r a k J * visitor r b J) (List.range 4) ∅

def row (U : ℕ) (s : Bool) (r : Fin 15) (k : ℕ) (law : Rows) (a b : ℕ) :=
  force (Nat.mul (result U s r a b k).toNat (Nat.pow 512 b)) fun v =>
  force (den (a+b) k) fun t =>
  (List.range (min 7 (a+b))).all fun i =>
    (List.range (a+b-i)).all fun j =>
    force (Radix.pick (i+1,j) (law.getD (12*a+b) [])) fun x =>
    (List.range 24).all fun d =>
      Nat.beq (Nat.div (Nat.shiftLeft (End.field 164 v (index (i+1) j d)) 176) t) (End.field 384 x d)

theorem shl (x y : ℕ) : Nat.shiftLeft x y = x * 2^y := Nat.shiftLeft_eq _ _
theorem wgt_eq (k n : ℕ) : wgt k n = ↑(weight k n) := by
  rw [wgt,Radix.force_eq,weight,Axis.weight]
  split
  · simp
  rw [shl,Nat.pow_eq,base,← pow_mul,mul_comm (n^k)]
  rfl

theorem loop_eq (m : ℕ) (f : ℕ → ℤ) : loop m f = ∑ x ∈ range m, f x := by
  induction m with
  | zero => simp [loop]
  | succ m ih => rw [loop,ih,sum_range_succ]


theorem delta_ext (C E w : Grid) (n : ℕ) (hc : ∀ i < n, C i = E i)
    (hw : ∀ i < n, w i ≤ E i) (f g : Grid → ℤ)
    (he : ∀ u, (∀ i < n, u i ≤ E i) → f u = g u) :
    delta C n f w = delta E n g w := by
  induction n generalizing f g with
  | zero => exact he _ (by simp)
  | succ n ih =>
    rw [delta,delta,hc n (by omega)]
    apply ih (fun i hi => hc i (by omega)) (fun i hi => hw i (by omega))
    intro u hu
    have e (x : ℕ) (hx : x ≤ E n) : f (update u n x) = g (update u n x) := by
      apply he
      intro i hi
      by_cases h : i = n
      · simpa [h]
      · rw [update_of_ne h]; exact hu i (by omega)
    have h := hw n (by omega)
    rw [e _ h]
    split
    · rfl
    · rw [e _ (by omega)]

theorem axis_eq (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → ℤ) :
    axis J c i f = if i ∈ J then ∑ x ∈ range (c i), f x else f (c i) := by
  rw [axis,Radix.force_eq,loop_eq]

theorem face_swap (C E : Grid) (J : Finset ℕ) (n : ℕ) (hc : ∀ i < n, C i = E i)
    (f g : Grid → ℤ) (he : ∀ u, (∀ i < n, u i ≤ E i) →
      (∀ i < n, i ∈ J ↔ u i < C i) → f u = g u) :
    face C J n f = face E J n g := by
  induction n generalizing f g with
  | zero => exact he _ (by simp) (by simp)
  | succ n ih =>
    have step (x : ℕ) (hx : x ≤ E n) (hy : n ∈ J ↔ x < C n) :
        face C J n (fun u => f (update u n x)) = face E J n (fun u => g (update u n x)) := by
      apply ih (fun i hi => hc i (by omega))
      intro u hu h
      apply he
      · intro i hi
        by_cases e : i = n
        · simpa [e]
        · rw [update_of_ne e]; exact hu i (by omega)
      · intro i hi
        by_cases e : i = n
        · simpa [e] using hy
        · rw [update_of_ne e]; exact h i (by omega)
    rw [face,face,hc n (by omega)]
    split
    next hj =>
      refine sum_congr rfl fun x h => step _ (mem_range.mp h).le ?_
      rw [hc n (by omega)]
      simp [hj,mem_range.mp h]
    next hj => exact step _ le_rfl (by simp [hj,hc n (by omega)])

theorem diff_eq (U : ℕ) (s : Bool) (r : Fin 15) (k : ℕ) (w : Grid) :
    delta (cap U s r) 4 (fun v => ↑(weight k (readAt U s r v))) w =
      diff U s r k (w 0) (w 1) (w 2) (w 3) := by
  have E : (fun v => (↑(weight k (readAt U s r v)) : ℤ)) =
      (fun v => gridW U s r k (v 0) (v 1) (v 2) (v 3)) := by
    funext v
    rw [gridW,wgt_eq]; rfl
  rw [E]
  rfl

def signed (f : Bool → ℕ) := (f true:ℤ) - ↑(f false)
theorem dn_eq (n i : ℕ) (f : ℕ → Bool → ℕ) :
    signed (dn n i f) = D n i (fun j => signed (f j)) := by
  simp only [signed,dn,D,Radix.force_eq,Nat.beq_eq,Bool.not_true,Bool.not_false]
  split
  · rfl
  · simp only [Nat.add_eq,Nat.cast_add]; ring

theorem valueN_eq (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :
    (↑(valueN U s r k x y z l) : ℤ) = gridW U s r k x y z l := by
  simp only [gridW,wgt,valueN,weightN,Radix.force_eq,Nat.beq_eq]
  split <;> rfl

theorem diffN_eq (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :
    signed (di U s r k x y z l) = diff U s r k x y z l := by
  simp only [diff,di,dn_eq]
  simp only [signed, Bool.false_eq_true,if_false,if_true,Nat.cast_zero,sub_zero,valueN_eq]


theorem piece_eq (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) (x y z l : ℕ) :
    piece U s r a k J x y z l =
      diff U s r k x y z l * (line U s r J x y z l:ℤ)^a := by
  simp only [piece,Nat.beq_eq,← diffN_eq,signed,Nat.pow_eq,Nat.cast_pow]
  split
  next h => rw [h,sub_self,zero_mul]
  · rfl

theorem owner_eq_face (U : ℕ) (s : Bool) (hr : r.val < 2) (a k : ℕ)
    (J : Finset ℕ) (hj : J ⊆ range 4) : ownersZ U s r a k J = owner U s r a k J := by
  let c := cap U s r
  let f (w : Grid) := piece U s r a k J (w 0) (w 1) (w 2) (w 3)
  have th : owner U s r a k J = face c J 4 f := by
    simp only [owner,axis_eq,face]
    rfl
  rw [th,ownersZ]
  rw [four hr]
  refine face_swap _ _ _ _ (edge_eq U s hr) _ _ ?_
  intro w hw he
  have eg : restricted (edge U s r) w 4 = J := by
    ext x
    by_cases h : x < 4
    · simp [restricted,h,he x h]
    · have h' : x ∉ J := fun m => h (mem_range.mp (hj m))
      simp [restricted,h,h']
  have ep : pay U s r J w = pay U s r J (quad (w 0) (w 1) (w 2) (w 3)) := by
    funext j
    simp only [pay,readAt]; rfl
  rw [own_eq _ _ hr _ hw,eg,ep]
  rw [delta_ext _ c w _ (edge_eq U s hr) hw _
    (fun v => ↑(weight k (readAt U s r v))) (fun v hv => by
      rw [read_rank _ _ hr _ (fun i => (hv _ i.isLt).trans_lt (cap_size U s r i))]; rfl)]
  unfold f
  rw [diff_eq,piece_eq]; rfl

theorem result_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ) :
    result U s r a b k = packed U s r a b k := by
  rw [result,subs_eq _ _ List.nodup_range,List.toFinset_range,packed_faces,four hr]
  refine sum_congr rfl fun J hJ => ?_
  rw [union_empty,visitor_eq hr _ (mem_powerset.mp hJ),owner_eq_face _ _ hr _ _ _ (mem_powerset.mp hJ)]

def slab (U : ℕ) (s : Bool) (r : Fin 15) (k l : ℕ) (law : Rows) (a : ℕ) :=
  (List.range (l+1-a)).all (row U s r k law a)

set_option exponentiation.threshold 512 in
theorem field_get (x d : ℕ) : End.field 384 x d = Radix.get x d := by
  change (x >>> (384*d)) % 2^384 = _
  rw [Nat.shiftRight_eq_div_pow,Radix.get,Radix.B,← pow_mul]

theorem rows_of_slabs (U : ℕ) (s : Bool) (hr : r.val < 2) (k l : ℕ) (law : Rows)
    (test : ∀ a, 0 < a → a < 8 → slab U s r k l law a = true) :
    RowsOk U s r k l law := by
  refine rows_of_packed hr ?_
  intro a b ha ha' hb i t hi hi' ht d hd
  have h := List.all_eq_true.mp (test a ha ha') b (List.mem_range.mpr (by omega))
  simp only [row,Radix.force_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have e := h i (by omega) t (by omega) d hd
  rw [Nat.beq_eq,shl,result_eq _ _ hr,field_get] at e
  exact e

/-- The same owner checks serve all loads. The two wider routes
share the last book. -/
def Checks (k a : ℕ) :=
  slab 16 false 0 k 11 (Radix.book k).first a = true ∧
  slab 16 false 1 k 7 (Radix.book k).raw a = true ∧
  slab 16 true 1 k 7 (Radix.book k).synth a = true ∧
  slab 32 false 1 k 7 (Radix.book k).wide a = true

theorem four_books {k : ℕ} (hk : k ≤ 2) (h : ∀ a, 0 < a → a < 8 → Checks k a) :
    Radix.FourBooks k :=
  books hk
    (rows_of_slabs _ _ (by decide) _ _ _ (fun a l u => (h a l u).1))
    (rows_of_slabs _ _ (by decide) _ _ _ (fun a l u => (h a l u).2.1))
    (rows_of_slabs _ _ (by decide) _ _ _ (fun a l u => (h a l u).2.2.1))
    (rows_of_slabs _ _ (by decide) _ _ _ (fun a l u => (h a l u).2.2.2))

end
end Pair54.Row.Live.Head
