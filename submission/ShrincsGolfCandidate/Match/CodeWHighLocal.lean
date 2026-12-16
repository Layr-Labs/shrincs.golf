-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighSmall

/-! Child weights for unscored moments. Compute the ungated rank polynomial,
then drop its zero-owner column only when the parent had no owner either.
This keeps paths which regain an owner through the next visitor group. -/
namespace Pair54.Row.Live.High.Local
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {U q a b k i j : ℕ} {r : Fin 15} {s : Bool}

def mass (k i j : ℕ) (x : ℚ) (p : Pop) :=
  if p 0 = i ∧ p 2 = j then x^k else 0
def prob (U : ℕ) (s : Bool) (r : Fin 15) (a b k i j : ℕ) :=
  rankLaw U s (origin r) a b (mass k i j)

theorem dead (hr : r.val < 14) (hk : k ≠ 0) :
    prob U s r 0 b k 0 j = 0 := by
  obtain ⟨κ,e⟩ := Axis.state_exists 0 b
  have eq := rankLaw_eq U s hr κ (origin r) (mass k 0 j)
  rw [e] at eq
  refine eq.symm.trans ?_
  have zero (v : Batch r (0+b)) : mass k 0 j (portion U s r κ (bundle (origin r) v))
      (children κ (origin r) v) = 0 := by
    rw [mass,portion_rank U s hr,e]
    split
    next h =>
      have z : ¬ live (Axis.point 0 b 0) (children κ (origin r) v) := by
        change ¬ (0 < (0:ℕ) ∨ _)
        simp [h.1]
      rw [if_neg z,zero_pow hk]
    next => rfl
  simp only [zero,umean,Finset.sum_const_zero,zero_div]

/- A head group contains at most eighteen 13-bit samples in the
exact part. Two more 9-bit target ranks leave four spare bits. -/
open Poly (sizes batch_card rankN own away box delta invert_box face face_eq box_sum_mul invert_div den)
open Head (four cap pay quad readAt read_rank cap_size edge_eq owner_eq depth leaves leaves_eq sibling_eq
  masks subs subs_eq D dn dn_eq signed axis axis_eq face_swap delta_ext)
open Flow (force)
def base := 2^256
def mark (p : Pop) := (base ^ (1*p 0+19*p 2) : ℕ)
def weight (k n : ℕ) := n^k
def raw (U : ℕ) (s : Bool) (r : Fin 15) (κ : State q) (k : ℕ) :=
  ∑ v : Batch r q, mark (children κ (origin r) v) * weight k (rankN U s κ v)

theorem limit (hr : r.val < 2) (κ : State q) (hq : q ≤ 18) (hk : k ≤ 2) (U : ℕ) (s : Bool) :
    (∑ v : Batch r q, weight k (rankN U s κ v)) < 2^256 := by
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 512^2) ?_) ?_
  · intro v _
    rw [weight]
    have h : rankN U s κ v ≤ 512 := (card_le_univ _).trans (sizes hr).1.le
    exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [sum_const,card_univ,batch_card hr,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)) (by decide)

theorem head_mass (hr : r.val < 2) (κ : State q) (v : Batch r q)
    (hq : q ≤ 18) (hi : i ≤ 18) (hl : 0 < population κ 0 ∨ 0 < i) :
    let p := children κ (origin r) v
    mass k i j (portion U s r κ (bundle (origin r) v)) p =
    (↑(if 1*p 0+19*p 2 = 1*i+19*j then weight k (rankN U s κ v) else 0 : ℕ) : ℚ) / 512^k := by
  have bound := (child_shape κ (origin r) v 0).1
  have sz := card_le_univ (group κ)
  rw [group_size,Fintype.card_fin] at sz
  simp only [cells,key,mem_product,mem_sigma,mem_range] at bound
  let p := children κ (origin r) v
  have eq : 1*p 0+19*p 2 = 1*i+19*j ↔ p 0 = i ∧ p 2 = j := by unfold p; omega
  dsimp only
  unfold p at eq
  simp only [mass,eq]
  rw [portion_rank U s (by omega)]
  split
  next h =>
    rw [if_pos (show live _ _ from hl.imp_right (by rw [h.1]; exact id)),share,(sizes hr).1]
    simp only [weight,rankN,div_pow,Nat.cast_ofNat,Nat.cast_pow]
  next => simp

theorem head_digit (hr : r.val < 2) (hk : k = 1 ∨ k = 2) (κ : State q)
    (hq : q ≤ 18) (hi : i ≤ 18) (hl : 0 < population κ 0 ∨ 0 < i) :
    prob U s r (population κ 0) (population κ 1) k i j =
      (End.field 256 (raw U s r κ k) (1*i+19*j) : ℚ) / den q k := by
  rw [prob,← rankLaw_eq U s (by omega) κ,raw]
  simp only [mark,base]
  rw [End.field_sum _ _ _ _ (limit hr κ hq (by omega : k ≤ 2) U s),umean,batch_card hr]
  simp only [head_mass hr κ _ hq hi hl,← sum_div,← Nat.cast_sum,den]
  rw [div_div]
  push_cast
  rfl

def linear (c : Pop) := c 0 * base^1 + c 2 * base^19 + c 3
theorem mark_add (p : Pop) (j : Fin 4) :
    mark (addClass p j) = mark p * (if j = 0 then base^1 else if j = 2 then base^19 else 1) := by
  unfold mark addClass
  split_ifs <;> first | rw [← pow_add]; congr 1; omega | rw [mul_one]; congr 1; omega

theorem factors_one (hr : r.val < 2) (c : Pop) (hc : c 1 = 0) (z : ℚ) (p : Pop) :
    applyCounts r c (fun u => z * (mark u:ℚ)) p =
      (↑(linear c)/8192*z) * (mark p:ℚ) := by
  rw [applyCounts,Fin.sum_univ_four,(sizes hr).2,hc,linear]
  simp only [mark_add]
  norm_num only [Fin.reduceEq,↓reduceIte]
  push_cast
  ring

theorem factors_many (hr : r.val < 2) (c : Pop) (hc : c 1 = 0) (z : ℚ) (n : ℕ) :
    (applyCounts r c)^[n] (fun u => z * (mark u:ℚ)) =
      fun p => ((↑(linear c)/8192)^n*z) * (mark p:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    funext p
    rw [factors_one hr c hc,pow_succ']; simp only [mul_assoc]

def atGrid (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) (u w : Grid) (T : Finset ℕ) :=
  weight k (ranksBelow U s r u) *
    linear (counts U s (origin r) w T 0)^a * linear (counts U s (origin r) w T 1)^b

theorem grid_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ)
    (u w : Grid) (T : Finset ℕ) :
    factors U s (origin r) w T a b (fun p => (↑(weight k (ranksBelow U s r u)) * (mark p:ℚ))) =
      (atGrid U s r a b k u w T : ℚ)/8192^(a+b) := by
  unfold factors
  rw [factors_many hr _ (counts_one _ _ _ _ _ 1),factors_many hr _ (counts_one _ _ _ _ _ 0)]
  have z : mark 0 = 1 := by simp [mark]
  dsimp only
  rw [z,atGrid,pow_add,div_pow,div_pow]
  push_cast
  ring

def transform (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  invert (edge U s r) (roundL r.val) fun u w =>
    exclude (edge U s r) (origin r) w fun T => (atGrid U s r a b k u w T:ℚ)

theorem raw_eq (hr : r.val < 2) (κ : State (a+b)) (e : population κ = Axis.point a b)
    (U k : ℕ) (s : Bool) :
    (raw U s r κ k : ℚ) = transform U s r a b k := by
  classical
  let l := origin r
  let f (u : Grid) (p : Pop) := (weight k (ranksBelow U s r u):ℚ) * (mark p:ℚ)
  let H := fun (v : Batch r (a+b)) (u w : Grid) =>
    if ∀ j < roundL r.val, threshold U s κ l v j ≤ w j then f u (children κ l v) else 0
  have g (v : Batch r (a+b)) : invert (edge U s r) (roundL r.val) (H v) =
      ↑(mark (children κ l v) * weight k (rankN U s κ v)) := by
    unfold H
    rw [invert_at _ _ _ (fun j _ => threshold_le _ _ _ _ _ j)
      (fun u => f u (children κ l v)),Nat.cast_mul,mul_comm]
    have eq (u : Grid) : ranksBelow U s r (restrictTo (roundL r.val) u) = ranksBelow U s r u := by
      unfold ranksBelow
      apply congrArg Finset.card
      apply filter_congr
      intro x _
      exact forall_congr' fun j => forall_congr' fun hj => by rw [restrictTo,if_pos hj]
    simp only [f,eq,rankN,l]
  have eq := umean_congr (fun v => (g v).symm)
  rw [umean,← Nat.cast_sum,batch_card hr,invert_mean] at eq
  have t (u w : Grid) : umean (Batch r (a+b)) (fun v => H v u w) =
      exclude (edge U s r) l w (fun T => ↑(atGrid U s r a b k u w T) / 8192^(a+b)) := by
    simp only [H,← exclude_eq,exclude,signed_mean]
    refine congrArg (signedSum _) (funext fun J => congrArg (signedSum _) (funext fun T => ?_))
    rw [factors_eq U s κ l w T (f u),e]
    exact grid_eq U s hr a b k u w T
  have ex (u w : Grid) : exclude (edge U s r) (origin r) w
      (fun T => ↑(atGrid U s r a b k u w T) / 8192^(a+b)) =
      exclude (edge U s r) (origin r) w (fun T => (atGrid U s r a b k u w T:ℚ)) / 8192^(a+b) := by
    simp only [exclude,signedSum,← mul_div_assoc,← sum_div]
  simp only [t,l,ex,Nat.cast_pow,Nat.cast_ofNat] at eq
  rw [invert_div] at eq
  exact (div_left_inj' (by positivity : (8192:ℚ)^(a+b) ≠ 0)).mp eq

def visitors (r : Fin 15) (J : Finset ℕ) (b : ℕ) :=
  signedSum J fun K =>
    signedSum (K.biUnion (sibling (origin r))) fun T => (linear (away r T):ℚ)^b

theorem excluded (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ) (u w : Grid) :
    exclude (edge U s r) (origin r) w (fun T => (atGrid U s r a b k u w T:ℚ)) =
      (weight k (ranksBelow U s r u):ℚ) * linear (Poly.own U s r w)^a * 512^b *
        visitors r (restricted (edge U s r) w (roundL r.val)) b := by
  simp only [exclude,visitors,signedSum,mul_sum]
  refine sum_congr rfl fun K hK => ?_
  refine sum_congr rfl fun T hT => ?_
  have sub : T ⊆ forbidden U s (origin r) w := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp (mem_powerset.mp hT hx)
    exact mem_biUnion.mpr ⟨j,mem_powerset.mp hK hj,hx⟩
  have ec : counts U s (origin r) w T 0 = Poly.own U s r w :=
    funext (owner_count U s (by omega) _ w T sub)
  have fc : linear (counts U s (origin r) w T 1) = 512 * linear (away r T) := by
    simp only [linear,foreign_count,(sizes hr).1,away]
    ring
  rw [atGrid,ec,fc,mul_pow]
  push_cast
  ring

def reduced (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  invert (edge U s r) (roundL r.val) fun u w =>
    (weight k (ranksBelow U s r u) : ℚ) * linear (Poly.own U s r w)^a *
      visitors r (restricted (edge U s r) w (roundL r.val)) b

theorem transform_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ) :
    transform U s r a b k = reduced U s r a b k * 512^b := by
  have mul (C : Grid) (n : ℕ) (H : Grid → Grid → ℚ) (d : ℚ) :
      invert C n (fun u w => H u w * d) = invert C n H * d := by
    induction n generalizing H with
    | zero => rfl
    | succ n ih =>
      simp only [invert,← sub_mul,← sum_mul,← add_mul]
      exact ih _
  rw [transform,reduced,← mul]
  apply congrArg (invert _ _)
  funext u w
  rw [excluded _ _ hr,mul_right_comm]

def visitorZ (r : Fin 15) (J : Finset ℕ) (b : ℕ) : ℤ :=
  ∑ K ∈ J.powerset, (-1:ℤ)^K.card *
    ∑ T ∈ (K.biUnion (sibling (origin r))).powerset,
      (-1:ℤ)^T.card * (linear (away r T):ℤ)^b

theorem visitors_eq (r : Fin 15) (J : Finset ℕ) (b : ℕ) :
    (visitorZ r J b : ℚ) = visitors r J b := by
  unfold visitorZ visitors signedSum
  push_cast
  rfl

def packed (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) : ℤ :=
  let C := edge U s r
  let n := roundL r.val
  box C n fun w => delta C n (fun u => weight k (ranksBelow U s r u)) w *
    ((linear (Poly.own U s r w):ℤ)^a * visitorZ r (restricted C w n) b)

theorem packed_eq (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :
    (packed U s r a b k:ℚ) = reduced U s r a b k := by
  unfold packed reduced
  dsimp only
  rw [← invert_box]
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_pow,visitors_eq,mul_assoc]

def ownersZ (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) : ℤ :=
  let C := edge U s r
  let n := roundL r.val
  face C J n fun w => delta C n (fun u => weight k (ranksBelow U s r u)) w *
    (linear (Poly.own U s r w):ℤ)^a

theorem packed_faces (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :
    packed U s r a b k = ∑ J ∈ (range (roundL r.val)).powerset,
      ownersZ U s r a k J * visitorZ r J b := by
  unfold packed ownersZ
  dsimp only
  simp only [face_eq]
  rw [box_sum_mul]
  apply congrArg (box _ _)
  funext w
  let C := edge U s r
  let n := roundL r.val
  have sub : restricted C w n ∈ (range n).powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem _ sub]
  · have h : ∀ j < n, (j ∈ restricted C w n ↔ w j < C j) :=
      fun j hj => by simp [restricted,hj]
    rw [if_pos h,mul_assoc]
  · intro J hJ ne
    have h : ¬ ∀ j < n, (j ∈ J ↔ w j < C j) := by
      intro yes
      apply ne
      ext j
      by_cases hj : j < n
      · simp [restricted,hj,yes j hj]
      · have : j ∉ J := fun m => hj (mem_range.mp (mem_powerset.mp hJ m))
        simp [restricted,hj,this]
    rw [if_neg h,zero_mul]
def token (r : Fin 15) (x : ℕ) :=
  if x = 0 then base^1 else if x % Mean.ml (r.val+1) = 0 then base^19 else 1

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

def visitor (r : Fin 15) (b : ℕ) (J : Finset ℕ) :=
  subs (fun K => (-1:ℤ)^K.card * guest r b K) (masks J) ∅

theorem visitor_eq (hr : r.val < 2) (b : ℕ) {J : Finset ℕ} (hj : J ⊆ range 4) :
    visitor r b J = visitorZ r J b := by
  have e : (masks J).toFinset = J := by
    ext x; simp [masks]; exact fun h => mem_range.mp (hj h)
  rw [visitor,subs_eq _ (masks J) (List.nodup_range.filter _),e,visitorZ]
  simp only [union_empty,guest_eq hr]

def price (r : Fin 15) (g : ℕ → ℕ) :=
  let v := if r.val = 0 then 2 else 1
  g 4 * base^1 + (v * g 0 + (v-1)*g 1) * base^19 +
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

def fastRead (U : ℕ) (s : Bool) (r : Fin 15) (x y z l : ℕ) :=
  Up.fetch (Up.fetch (Up.fetch (Up.fetch (CDF.grid U s r) x []) y []) z []) l 0

def gridW (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  (↑(weight k (fastRead U s r x y z l)) : ℤ)
def diff (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  let c := cap U s r
  D (c 0) x fun i => D (c 1) y fun j =>
    D (c 2) z fun t => D (c 3) l (gridW U s r k i j t)

def line (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  price r (pay U s r J (quad x y z l))

def valueN (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :=
  Nat.pow (fastRead U s r x y z l) k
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


theorem fastRead_eq (U : ℕ) (s : Bool) (r : Fin 15) :
    fastRead U s r = CDF.read (CDF.grid U s r) := by
  funext x y z l
  simp only [fastRead,Up.fetch_eq,CDF.read]

theorem diff_eq (U : ℕ) (s : Bool) (r : Fin 15) (k : ℕ) (w : Grid) :
    delta (cap U s r) 4 (fun v => ↑(weight k (readAt U s r v))) w =
      diff U s r k (w 0) (w 1) (w 2) (w 3) := by
  have E : (fun v => (↑(weight k (readAt U s r v)) : ℤ)) =
      (fun v => gridW U s r k (v 0) (v 1) (v 2) (v 3)) := by
    funext v
    rw [gridW,fastRead_eq]; rfl
  rw [E]
  rfl

theorem diffN_eq (U : ℕ) (s : Bool) (r : Fin 15) (k x y z l : ℕ) :
    signed (di U s r k x y z l) = diff U s r k x y z l := by
  simp only [diff,di,dn_eq]
  simp only [signed, Bool.false_eq_true,if_false,if_true,Nat.cast_zero,sub_zero,valueN,Nat.pow_eq]
  rfl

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



/- Keep only nonzero differences. The resulting two lists are
independent of the number of owners and of all visitor draws. -/
def prefixPrice (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  let c := cap U s r
  let f := fastRead U s r
  let d := if r.val = 0 then 2 else 1
  let p := if 0 ∈ J then 0 else f (c 0) (c 1) (c 2) (c 3)
  let q := if 1 ∈ J then 0 else f x (c 1) (c 2) (c 3)
  let t := if 2 ∈ J then 0 else f x y (c 2) (c 3)
  let u := if 3 ∈ J then 0 else f x y z (c 3)
  let w := if 4 ∈ J then 0 else f x y z l
  w * base^1 + (d*p + (d-1)*q) * base^19 + ((8-d)*p + (5-d)*q + 2*t + u)

abbrev Terms := List (ℕ × ℕ)
def grow (n : ℕ) (f : ℕ → Terms → Terms) (xs : Terms) :=
  Nat.rec (motive := fun _ => Terms) xs (fun i ys => f i ys) n
def gather (J : Finset ℕ) (c : Grid) (i : ℕ) (f : ℕ → Terms → Terms) (xs : Terms) :=
  force (c i) fun n => if i ∈ J then grow n f xs else f n xs
def terms (U : ℕ) (s : Bool) (r : Fin 15) (k : ℕ) (J : Finset ℕ) (b : Bool) :=
  let c := cap U s r
  let row := fun x y z l (xs : Terms) =>
    let f := di U s r k x y z l
    force (if b then Nat.sub (f true) (f false) else Nat.sub (f false) (f true))
      fun v => if Nat.beq v 0 then xs else force (prefixPrice U s r J x y z l) fun t => (v,t)::xs
  gather J c 0 (fun x => gather J c 1 (fun y =>
    gather J c 2 (fun z => gather J c 3 (row x y z)))) []
def dot (a : ℕ) (xs : Terms) :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ t => Nat.add t (Nat.mul p.1 (Nat.pow p.2 a))) xs
def faceSum (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) :=
  signed fun b => dot a (terms U s r k J b)
def totalSum (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  subs (fun J => faceSum U s r a k J * visitor r b J) (List.range 4) ∅


open Head.Strip (spanAt reverse_sum over_axis)

theorem gather_eq (a : ℕ) (J : Finset ℕ) (c : Grid) (i : ℕ)
    (f : ℕ → Terms → Terms) (g : ℕ → ℕ)
    (h : ∀ j xs, dot a (f j xs) = dot a xs + g j) (xs : Terms) :
    dot a (gather J c i f xs) = dot a xs + ∑ j ∈ spanAt J c i, g j := by
  rw [gather,Radix.force_eq,spanAt]
  split
  · generalize c i = n
    induction n with
    | zero => simp [grow]
    | succ n ih =>
      change dot a (f n (grow n f xs)) = _
      rw [h,ih,sum_range_succ,add_assoc]
  · rw [sum_singleton,h]

def component (b : Bool) (f : Bool → ℕ) :=
  if b then Nat.sub (f true) (f false) else Nat.sub (f false) (f true)

def shareAt (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ)
    (b : Bool) (x y z l : ℕ) :=
  component b (di U s r k x y z l) * prefixPrice U s r J x y z l ^ a

theorem dot4 (J : Finset ℕ) (c : Grid) (a : ℕ)
    (v t : ℕ → ℕ → ℕ → ℕ → ℕ) :
    dot a (gather J c 0 (fun x => gather J c 1 (fun y =>
      gather J c 2 (fun z => gather J c 3 (fun l xs =>
      force (v x y z l) fun u => if Nat.beq u 0 then xs else
        force (t x y z l) fun p => (u,p)::xs)))) []) =
      ∑ x ∈ spanAt J c 0, ∑ y ∈ spanAt J c 1,
      ∑ z ∈ spanAt J c 2, ∑ l ∈ spanAt J c 3, v x y z l * t x y z l ^ a := by
  refine Eq.trans ?_ (Nat.zero_add _)
  refine gather_eq a J c 0 _ _ ?_ []
  intro x xs
  refine gather_eq a J c 1 _ _ ?_ xs
  intro y ys
  refine gather_eq a J c 2 _ _ ?_ ys
  intro z zs
  refine gather_eq a J c 3 _ _ ?_ zs
  intro l ls
  simp only [Radix.force_eq,Nat.beq_eq]
  split
  next h => rw [h,zero_mul,add_zero]
  next => rfl

theorem dot_eq (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) (b : Bool) :
    let c := cap U s r
    dot a (terms U s r k J b) = ∑ x ∈ spanAt J c 0, ∑ y ∈ spanAt J c 1,
      ∑ z ∈ spanAt J c 2, ∑ l ∈ spanAt J c 3, shareAt U s r a k J b x y z l := by
  exact dot4 J (cap U s r) a (fun x y z l => component b (di U s r k x y z l)) (prefixPrice U s r J)
theorem shareAt_eq (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) (x y z l : ℕ) :
    signed (fun b => shareAt U s r a k J b x y z l) = piece U s r a k J x y z l := by
  have v : prefixPrice U s r J x y z l = line U s r J x y z l := by
    simp only [prefixPrice,fastRead_eq]
    rfl
  rw [piece_eq,← diffN_eq]
  simp only [signed,shareAt,v,component,if_true,Bool.false_eq_true,if_false,Nat.cast_mul,
    Nat.cast_pow,← sub_mul,Nat.sub_eq]
  congr 1
  omega

theorem faceSum_eq (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) :
    faceSum U s r a k J = owner U s r a k J := by
  simp only [faceSum,signed,dot_eq,Nat.cast_sum,← sum_sub_distrib,owner,over_axis]
  rw [← reverse_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun l _ => ?_
  exact shareAt_eq _ _ _ _ _ _ _ _ _ _

theorem totalSum_eq (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :
    totalSum U s r a b k = result U s r a b k := by
  simp only [totalSum,result,faceSum_eq]

def headNum (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  (totalSum U s r a b k * 512^b).toNat

theorem head_prob (hr : r.val < 2) (hk : k = 1 ∨ k = 2) (hq : a+b ≤ 18)
    (hi : i ≤ 18) (hl : 0 < a ∨ 0 < i) :
    prob U s r a b k i j =
      (End.field 256 (headNum U s r a b k) (1*i+19*j) : ℚ) / den (a+b) k := by
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have eq := (raw_eq hr κ e U k s).trans (transform_eq U s hr a b k)
  rw [← packed_eq,← result_eq U s hr] at eq
  have eq' : (raw U s r κ k : ℤ) = result U s r a b k * (512:ℤ)^b := by exact_mod_cast eq
  have nat : raw U s r κ k = headNum U s r a b k := by
    simpa [headNum,totalSum_eq] using
      congrArg Int.toNat eq'
  have t := head_digit (U := U) (s := s) (j := j) hr hk κ hq hi (by rw [e]; exact hl)
  rw [nat,e] at t
  exact t

end
end Pair54.Row.Live.High.Local

/- The eight-leaf middle law needs only one child coordinate. Setting
the score base to one collapses all scores before coefficient extraction.
Use 160 bits for twelve 11-bit samples and two 8-bit ranks. -/
namespace Pair54.Row.Live.High.Local
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
open Axis (entry entry_eq gG G_eq)
open P512S (Leaf FS fl nu get_mem get_out Sb fil_sum FS_nat sum800 fc_eq)
open PWS (Wd tw tau Tc tau_cap pbn TT_eq TT_shape pb_eq)
open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL (TT pt pts)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab ac fN_eq get_tab get_mp ac_eq fo_eq sumR)


def ownerTable (LL : List (List (List ℕ))) (i : ℕ) : List (List ℕ) :=
  tab 8 fun S => tab 13 fun a => ac (fun e => Nat.mul (get 0 e i)
    (Nat.pow (get 0 e 3) a)) (get [] LL S) 0

noncomputable def zN (m B Y q a b : ℕ) : ℕ :=
  Nat.sub (zp (ownerTable (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) 1) (frn q Y) a b)
    (zp (ownerTable (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) 2) (frn q Y) a b)

theorem zp_eq (m B Y : ℕ) {q a b i : ℕ} (ha : a < 13) (hb : b ≤ q) :
    (zp (ownerTable (tab 8 fun S => fil S (pts (mp (mp (mp (entry m B))) TT) Y)) i) (frn q Y) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z) ^ a * FS (fl x y z) b Y) := by
  set G := mp (mp (mp (entry m B))) TT
  have hp : pts G Y = (List.range 800).map fun i => pt G Y (i / 80) (i / 8 % 10) (i % 8) := by
    unfold pts tab
    simp only [fN_eq]
    exact fo_eq _ _ _ |>.trans (by rw [List.foldr_cons_eq_append]; simp; intros; rfl)
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (ownerTable (tab 8 fun S => fil S (pts G Y)) i) S) a) (get 0 (get [] (frn q Y) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 : ℕ) : ℤ) ^ a * FS (Sb S) b Y
          else 0 := fun S hS => by
    rw [mem_range] at hS
    unfold ownerTable frn
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, ac_eq, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, fil_sum,
      hp, List.map_map, sumR, Nat.mul_eq, Nat.cast_mul, ← FS_nat hS, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [Function.comp, e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have k1 : k / 80 < 10 := by omega
  have k2 : k / 8 % 10 < 10 := by omega
  have k3 : k % 8 < 8 := by omega
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have e3 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 = Tc (k / 80) (k / 8 % 10) (k % 8) * Y + pbn (k / 80) (k / 8 % 10) (k % 8) := by
    rw [← TT_eq k1 k2 k3, ← pb_eq k1 k2 k3]; rfl
  rw [e3]; push_cast; ring

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum over all outcomes. -/
theorem zN_eq (m B Y : ℕ) {q s : ℕ} (M : Finset Z) (l : Leaf) (hs : Fintype.card Z = s) (hM : M.card < 13) (hq : s ≤ q) :
    zN m B Y q M.card (s - M.card) = ∑ r : Z → Leaf, ∑ v : M → Wd, entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card := by
  have h := PWS.count M l Y (fun a b c => (gG m B a b c : ℤ)) (fun b c => by simp [gG]) (fun a c => by simp [gG])
    fun a b => by simp [gG]
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  have e : ∀ r v, gG m B (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) =
      entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) := fun r v =>
    if_pos ⟨Nat.lt_succ_of_le (c0 r v), Nat.lt_succ_of_le (c1 r v), Nat.lt_succ_of_le (c2 r v)⟩
  simp only [e] at h
  have hb : s - M.card ≤ q := by omega
  have p1 := zp_eq m B Y (i := 1) hM hb
  have p2 := zp_eq m B Y (i := 2) hM hb
  have d : ∀ x y z, nu (fun a b c => (gG m B a b c : ℤ)) x y z = ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) 1 : ℕ) : ℤ) -
      ((get 0 (pt (mp (mp (mp (entry m B))) TT) Y x y z) 2 : ℕ) : ℤ) := fun x y z => by
    change _ = ((dP _ x y z : ℕ) : ℤ) - ((dN _ x y z : ℕ) : ℤ)
    unfold dP dN nu
    simp only [G_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  simp only [d, sub_mul, sum_sub_distrib, hs] at h
  rw [← p1, ← p2] at h
  have h' : ((∑ r : Z → Leaf, ∑ v : M → Wd, entry m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) h
  unfold zN
  rw [Nat.sub_eq]
  omega

end

end
end Pair54.Row.Live.High.Local

namespace Pair54.Row.Live.High.Local
open ShrincsGolfCandidate.CodeW Finset Function
open Axis (Trial hits n point deal Middle same only full owner)
open P512S (Leaf)
open PWS (Wd tw)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_restrict_finset)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {r : Fin 15} {U a b k q i j : ℕ} {s : Bool}

def middleNum (k a b : ℕ) := zN k 1 (2^160) 12 a b

theorem small (M : Finset (Fin q)) (hq : q ≤ 12) (hk : k ≤ 2) :
    (∑ v : Trial M, Axis.weight k (n M v)) < 2^160 := by
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 255^2) ?_) ?_
  · intro v _
    rw [Axis.weight]
    split
    · exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (PWS.Tc_le _ _ _) k).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
  have hm := (card_le_univ M).trans (by simpa using hq)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right
    (by decide) hq) (Nat.pow_le_pow_right (by decide) hm))) (by decide)


theorem middleNum_eq (M : Finset (Fin (a+b))) (hm : M.card = a) (hq : a+b ≤ 12) (k : ℕ) :
    middleNum k a b = ∑ v : Trial M, (2^160)^(Axis.hits v.1) * Axis.weight k (n M v) := by
  have t := zN_eq k 1 (2^160) M 0 (Fintype.card_fin _) (by omega) hq
  rw [hm, Nat.add_sub_cancel_left] at t
  rw [middleNum,t,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  rw [Axis.entry_eq,one_pow,mul_one,mul_comm]
  rfl

theorem portion_eq (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (U : ℕ) (s : Bool) (x : Fin (a+b) → Leaf) (v : Fin (a+b) → Wd)
    (hl : 0 < a ∨ 0 < Axis.hits x) :
    portion U s r κ (bundle (origin r) (deal h (x,v))) =
      (tw (layer κ 0) 0 x (fun i => v i) : ℚ)/255 := by
  classical
  have nc : (layer κ 0).Nonempty ∨ ∃ j, x j = 0 := by
    rcases hl with ha | hx
    · exact .inl (card_pos.mp (show 0 < population κ 0 by rw [e]; exact ha))
    · obtain ⟨j,hj⟩ := card_pos.mp hx
      exact .inr ⟨j,(mem_filter.mp hj).2⟩
  rw [← PWS.frZ_tw _ _ _ _ nc,PWS.frZ,portion,← umean_equiv (Local11.rank15 r h.lo h.hi)]
  apply umean_congr
  intro w
  apply if_congr _ rfl rfl
  have nz : (∃ i, κ i = 0) ∨ ∃ i, κ i ≤ 1 ∧
      (deal h (x,v) i).1.val = (origin r).val := by
    rcases nc with g | ⟨j,hj⟩
    · exact .inl (by simpa [layer,Finset.Nonempty] using g)
    · exact .inr ⟨j,Axis.owner κ e j,(show (x j).val = (0 : Leaf).val from congrArg Fin.val hj)⟩
  simp only [accepts,PWS.covZ,nc,true_implies,and_true,true_and,bundle,tip,h.hi,if_true,
    show r.val ≠ 14 by have := h.hi; omega,false_and,or_false,Axis.width h,nz]
  refine ⟨fun f j => ?_,fun f j hj => ?_⟩
  · rcases f j j.isLt with ⟨i,hi,hx,hb⟩ | he
    · refine Or.inl ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,hx,?_⟩
      rw [Local11.digit15 (U := U) s r h.lo h.hi w,Local11.digit15 (U := U) s r h.lo h.hi (v i)]
      exact hb
    · refine Or.inr fun y hy hz => ?_
      obtain ⟨i,_,hi⟩ := he y.val y.isLt hy hz
      exact ⟨i, Fin.ext hi⟩
  · rcases f ⟨j,hj⟩ with ⟨i,hx,hb⟩ | he
    · refine Or.inl ⟨i.val,(mem_filter.mp i.property).2,hx,?_⟩
      rw [Local11.digit15 (U := U) s r h.lo h.hi w,Local11.digit15 (U := U) s r h.lo h.hi (v i)] at hb
      exact hb
    · refine Or.inr fun y hy ha hb => ?_
      obtain ⟨i,hi⟩ := he ⟨y,hy⟩ ha hb
      exact ⟨i,Axis.owner κ e i,congrArg Fin.val hi⟩


def bucket (k i : ℕ) (M : Finset (Fin q)) (v : Trial M) :=
  (↑(if Axis.hits v.1 = i then Axis.weight k (n M v) else 0 : ℕ) : ℚ) / 255^k

theorem at_hits (h : Middle r) (κ : State (a+b)) (e : population κ = point a b)
    (hl : 0 < a ∨ 0 < i) (hk : k ≠ 0) (x : Fin (a+b) → Leaf) (v : Fin (a+b) → Wd) :
    mass k i 0 (portion U s r κ (bundle (origin r) (deal h (x,v))))
      (children κ (origin r) (deal h (x,v))) =
    bucket k i (layer κ 0) (x,fun j => v j) := by
  simp only [mass,only h,Axis.same h κ e,and_true,bucket]
  split
  next hx =>
    rw [portion_eq h κ e U s x v (by rwa [hx]),div_pow]
    have pw (t : ℕ) : Axis.weight k t = t^k := by
      rw [Axis.weight]
      split
      next z => rw [z,zero_pow hk]
      next => rfl
    simp only [pw,n,Nat.cast_pow]
  next => simp

theorem mid_prob (h : Middle r) (hl : 0 < a ∨ 0 < i) (hq : a+b ≤ 12)
    (hk : k = 1 ∨ k = 2) :
    prob U s r a b k i 0 =
      (End.field 160 (middleNum k a b) i : ℚ) / Axis.den a b k := by
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  let M := layer κ 0
  have hm : M.card = a := show population κ 0 = a by rw [e]; rfl
  calc
    _ = umean (Trial M) (bucket k i M) := by
      have g := rankLaw_eq U s h.hi κ (origin r) (mass k i 0)
      rw [e] at g
      refine g.symm.trans ?_
      rw [← umean_equiv (deal h),umean_prod,umean_prod]
      apply umean_congr
      intro x
      simp only [at_hits h κ e hl (by omega : k ≠ 0)]
      exact umean_restrict_finset M (fun v => bucket k i M (x,v))
    _ = _ := by
      rw [middleNum_eq M hm hq,End.field_sum _ _ _ _ (small M hq (by omega : k ≤ 2)),umean,
        Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hm]
      simp only [bucket,← sum_div,← Nat.cast_sum,Axis.den]
      rw [div_div,mul_comm (255^k : ℚ)]
      push_cast
      rfl

theorem off (h : Middle r) (hj : j ≠ 0) : prob U s r a b k i j = 0 := by
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have g := rankLaw_eq U s h.hi κ (origin r) (mass k i j)
  rw [e] at g
  refine g.symm.trans ?_
  simp [mass,only h,Ne.symm hj,umean]

end
end Pair54.Row.Live.High.Local

namespace Pair54.Row.Live.High.Local
open ShrincsGolfCandidate.CodeW Finset Function Flow
open Up (Table read ceilQ units plus draws back)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable {r : Fin 15} {k q U a b e o i j : ℕ} {s : Bool}

/-- Drop local coverage only above the exact group cutoff. -/
def cutoff (r : Fin 15) := if r.val = 0 then 18 else 12
def rate (U : ℕ) (s : Bool) (r : Fin 15) (a b k i j : ℕ) :=
  if a+i = 0 then 0 else
  if r.val < 2 then
    ceilQ (End.field 256 (headNum U s r a b k) (i+19*j) * 2^176) (Poly.den (a+b) k)
  else if j = 0 then
    ceilQ (End.field 160 (middleNum k a b) i * 2^176) (Axis.den a b k)
  else 0

def last (k : ℕ) : Table := fun a _ _ =>
  if a ≤ 7 then Up.terminal k a 0 0 else
  if a ≤ 28 then nth 0 (if k = 1 then Window.coeff1 else Window.coeff2) a * 2^152
  else 2^248

def sumRow (r : Fin 15) (m : ℕ) (c : ℕ → ℕ → ℕ) (v : Table) :=
  ceilQ (plus (m+1) fun i => if r.val < 2 then
    plus (m+1-i) fun j => Up.term (c i j) (v i 0 j)
    else Up.term (c i 0) (v i 0 0)) (2^176)

def row (U q k : ℕ) (s : Bool) (r : Fin 15) (v : Table) : Table := fun a b e =>
  if a = 0 ∧ b < 2^roundL r.val then 0 else
  force (a+b) fun m => force (q-(m+e)) fun o =>
    let f := back r v e o
    if m ≤ cutoff r then sumRow r m (rate U s r a b k) f
    else draws (hits r) (2^roundL r.val) f m 0 0 0

def middle (q k n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) (last k) (fun _ f => row 32 q k false 2 f) n

def first (U q k : ℕ) (s : Bool) :=
  row U q k s 0 (row U q k s 1 (middle q k 12))

def start (U q k : ℕ) (s : Bool) :=
  draws (weights U) 64 (first U q k s) q 0 0 0

def amount (U q k : ℕ) :=
  ceilQ (3*start U q k true+5*start U q k false) 8

theorem last_ok (hk : k = 1 ∨ k = 2) (p : Pop) :
    endpoint k p ≤ read (last k) p := by
  rw [Up.read,last]
  split
  next h =>
    have t := Up.terminal_ok hk p h
    exact t
  split
  next h =>
    have t := Local11.End15.num_ok Local11.End15.np Local11.End15.checked h
    have sc (x : ℕ) : units (x*2^152) = (x:ℚ)/2^96 := by
      unfold units; push_cast; ring
    rw [sc]
    rcases hk with rfl|rfl
    · exact t.1
    · exact t.2
  next =>
    obtain ⟨κ,e⟩ := realize p (q := load p) rfl
    have one : units (2^248) = 1 := by norm_num [units]
    rw [one,← e]
    have t := (chain_bounds 16 false k (byPop zeroScore) 1 (fun _ => 14)
      (representative (load p) (population κ)) (fun _ => 1) 1 (fun _ => ⟨zero_le_one,le_rfl⟩)).2
    rcases hk with rfl|rfl
    · exact (last_exact 16 false κ).1.symm.le.trans t
    · exact (last_exact 16 false κ).2.symm.le.trans t

theorem rate_ok (hr : r.val < 14) (hk : k = 1 ∨ k = 2)
    (hm : a+b ≤ cutoff r) (hi : i ≤ a+b) :
    prob U s r a b k i j ≤ (rate U s r a b k i j:ℚ)/2^176 := by
  have round (x : ℕ) {d : ℕ} (hd : 0 < d) :
      (x:ℚ)/d ≤ (ceilQ (x*2^176) d:ℚ)/2^176 := by
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
    rw [← Nat.cast_ofNat (R := ℚ) (n := 2),← Nat.cast_pow,← Nat.cast_mul]
    exact Up.ceilQ_ok _ hd
  rw [rate]
  split
  next z =>
    rw [show a = 0 by omega,show i = 0 by omega,dead hr (by omega)]
    simp
  next z =>
    have hl : 0 < a ∨ 0 < i := by omega
    unfold cutoff at hm
    split
    next h =>
      have le : a+b ≤ 18 := by split at hm <;> omega
      rw [head_prob h hk le (hi.trans le) hl,one_mul]
      exact round _ (by unfold Poly.den; positivity)
    next h =>
      have mid : Axis.Middle r := ⟨by omega,hr⟩
      split
      next eq =>
        subst j
        rw [mid_prob mid hl (by split at hm <;> omega) hk]
        exact round _ (by unfold Axis.den; positivity)
      next ne => simp [off mid ne]

def child (m i j : ℕ) : Pop := ![i,0,j,m-i-j]

theorem step_sum (hr : r.val < 14) (p : Pop) (f : Pop → ℚ) :
    let m := p 0+p 1
    step U s k r p f = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i),
      prob U s r (p 0) (p 1) k i j * propagate r p f (child m i j) := by
  obtain ⟨κ,e⟩ := realize p (q := load p) rfl
  rw [← e]
  dsimp only
  rw [step,rankStep_zero U s hr]
  simp only [prob,← rankLaw_eq U s hr κ,← umean_mul_right,← umean_sum]
  apply umean_congr
  intro v
  let c := children κ (origin r) v
  have h := child_shape κ (origin r) v 0
  have he : child (population κ 0+population κ 1) (c 0) (c 2) = c := h.2
  have b := h.1
  simp only [cells,mem_product,mem_sigma,key] at b
  rw [sum_eq_single_of_mem (c 0) b.1.1]
  · rw [sum_eq_single_of_mem (c 2) b.1.2]
    · simp only [mass,he,c,and_self,if_true]
      exact propagate_mul r _ _ _ _
    · intro j _ hj
      exact mul_eq_zero_of_left (if_neg fun z => hj z.2.symm) _
  · intro i _ hi
    exact sum_eq_zero fun j _ => mul_eq_zero_of_left (if_neg fun z => hi z.1.symm) _

theorem sumRow_eq (r : Fin 15) (m : ℕ) (c : ℕ → ℕ → ℕ) (v : Table)
    (hz : 2 ≤ r.val → ∀ i j, j ≠ 0 → c i j = 0) :
    sumRow r m c v =
      ceilQ (∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), c i j * v i 0 j) (2^176) := by
  rw [sumRow,Up.plus_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  split
  · simp only [Up.plus_eq,Up.term_eq]
  next h =>
    have := mem_range.mp hi
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),Up.term_eq]
    exact fun j _ ne => mul_eq_zero_of_left (hz (by omega) i j ne) _

theorem sum_ok (hr : r.val < 14) (hk : k = 1 ∨ k = 2) (p : Pop)
    (hm : p 0+p 1 ≤ cutoff r) (v : Table) :
    step U s k r p (read v) ≤ units (sumRow r (p 0+p 1)
      (rate U s r (p 0) (p 1) k) (back r v (p 2) (p 3))) := by
  rw [step_sum hr,sumRow_eq _ _ _ _ (by
    intro lo i j hj
    simp [rate,not_lt.mpr lo,hj])]
  refine le_trans ?_ (Up.ceil_units _ (by positivity))
  simp only [units,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,sum_div]
  refine sum_le_sum fun i hi => sum_le_sum fun j _ => ?_
  let t := child (p 0+p 1) i j
  have nn : 0 ≤ propagate r p (read v) t :=
    transfer_nn r 3 _ (transfer_nn r 2 _ (fun _ => Up.units_nn _)) _
  refine (mul_le_mul (rate_ok hr hk hm (Nat.le_of_lt_succ (mem_range.mp hi)))
    (Up.back_ok r p v t) nn (div_nonneg (Nat.cast_nonneg _) (by positivity))).trans ?_
  change _ * units (back r v (p 2) (p 3) i 0 j) ≤ _
  rw [units]
  exact le_of_eq (by rw [div_mul_div_comm,div_div,mul_comm (2^176 : ℚ)])

theorem row_ok (hr : r.val < 14) (hk : k = 1 ∨ k = 2) (p : Pop) (hp : load p = q) (v : Table) :
    step U s k r p (read v) ≤ read (row U q k s r v) p := by
  rw [load,Fin.sum_univ_four] at hp
  rw [Up.read,row]
  split
  next h =>
    rw [empty hr (by omega) h.1 h.2]
    exact Up.units_nn _
  rw [Radix.force_eq,Radix.force_eq,show q - (p 0 + p 1 + p 2) = p 3 by omega]
  dsimp only
  split
  next h => exact sum_ok hr hk p h v
  next => exact Up.free_ok U s k hr p v


theorem middle_row (U : ℕ) (s : Bool) (lo : 2 ≤ r.val) (hr : r.val < 14) (v : Table) :
    row U q k s r v = row 32 q k false 2 v := by
  have tr (c : Fin 4) : traffic r c = traffic 2 c := by
    simp [traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
  have hit : hits r = hits 2 := by simp [hits,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
  have wd : roundL r.val = roundL 2 := Axis.width ⟨lo,hr⟩
  have cut : cutoff r = cutoff 2 := by rw [cutoff,if_neg (by omega)]; rfl
  have w (a b : ℕ) : rate U s r a b k = rate 32 false 2 a b k := by
    funext x y
    rw [rate,if_neg (by omega : ¬r.val < 2)]
    rfl
  funext a b e
  simp only [row,back,tr,hit,wd,w,cut,sumRow,if_neg (by omega : ¬r.val < 2)]
  rfl

def vector (U q k : ℕ) (s : Bool) (n : ℕ) :=
  if n = 0 then first U q k s
  else if n = 1 then row U q k s 1 (middle q k 12)
  else middle q k (14-n)

theorem envelope (U q : ℕ) (hk : k = 1 ∨ k = 2) (s : Bool) :
    Envelope U q k s (fun n => read (vector U q k s n)) := by
  constructor
  · intro p _
    exact last_ok hk p
  intro r hr p hp
  right
  split
  · exact Up.units_nn _
  suffices step U s k r p (read (vector U q k s (r.val+1))) ≤ read (vector U q k s r.val) p from this
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    exact row_ok (by decide : (0 : Fin 15).val < 14) hk p hp _
  by_cases h : r.val = 1
  · obtain rfl : r = 1 := Fin.ext h
    exact row_ok (by decide : (1 : Fin 15).val < 14) hk p hp _
  have l : 2 ≤ r.val := by omega
  have E (n : ℕ) (hn : 2 ≤ n) : vector U q k s n = middle q k (14-n) := by
    rw [vector,if_neg (by omega),if_neg (by omega)]
  rw [E _ l,E _ (by omega), show 14-r.val = (14-(r.val+1))+1 by omega]
  let v := middle q k (14-(r.val+1))
  change step U s k r p (read v) ≤ read (row 32 q k false 2 v) p
  rw [← middle_row U s l hr v]
  exact row_ok hr hk p hp v

theorem mix_le (U q k : ℕ) :
    mix U q (fun s n => read (vector U q k s n)) ≤ units (amount U q k) := by
  have est (s : Bool) : seed U (read (vector U q k s 0)) q 0 ≤ units (start U q k s) :=
    Up.start_ok U (first U q k s) q 0
  rw [mix,amount]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (est true) (by norm_num))
    (mul_le_mul_of_nonneg_left (est false) (by norm_num))) (by norm_num)) ?_
  refine le_trans ?_ (Up.ceil_units _ (by decide))
  simp only [Up.units,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_div_assoc,add_div,le_refl]

theorem fits {b n d : ℕ} (e : b+d=248) (hk : k = 1 ∨ k = 2) (h : amount U q k ≤ n*2^d) :
    Fits U q k (Loss.units b n) := by
  refine ⟨_,envelope U q hk,(mix_le U q k).trans ?_⟩
  rw [Up.units,Loss.units,← e,pow_add]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_mul_right _ _ (by positivity)]

theorem ceilings_of (hi : i < 3)
    (h1 : amount (owners i) q 1 ≤ (Window.source7 i q).mean * 2^48)
    (h2 : amount (owners i) q 2 ≤ (Window.source7 i q).sec * 2^16) :
    marginal (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  ⟨(fits (b := 200) rfl (.inl rfl) h1).bound (PWK.owner_route hi) (.inl rfl),
   (fits (b := 232) rfl (.inr rfl) h2).bound (PWK.owner_route hi) (.inr rfl)⟩

end
end Pair54.Row.Live.High.Local

namespace Pair54.Row.Live.High.Local
open ShrincsGolfCandidate.CodeW Finset Function Flow
open Up (Table read ceilQ units plus draws back)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable {r : Fin 15} {k q U a b e o i j : ℕ} {s : Bool}
set_option exponentiation.threshold 100000

/-- The first grid is common. The second grid also agrees on both wide routes. -/
theorem row_eq {V : ℕ} {t : Bool} (h : r.val = 0 ∨ (U ≠ 16 ∧ V ≠ 16)) (v : Table) :
    row U q k s r v = row V q k t r v := by
  have hc : Head.cap U s r = Head.cap V t r := by
    funext j
    rcases h with e|⟨u,w⟩
    · simp only [Head.cap,CDF.size,e,if_true]
    · simp only [Head.cap,CDF.size,u,w,if_false]
  have hg : CDF.grid U s r = CDF.grid V t r := by
    rcases h with e|⟨u,w⟩
    · simp only [CDF.grid,e,if_true]
    · simp only [CDF.grid,u,w,if_false]
  funext a b e
  have he (a b : ℕ) : headNum U s r a b k = headNum V t r a b k := by
    simp only [headNum,totalSum,faceSum,terms,di,prefixPrice,valueN,fastRead,hc,hg]
  have hr (a b : ℕ) : rate U s r a b k = rate V t r a b k := by
    funext i j
    simp only [rate,he]
  simp only [row,hr]

def wide (U q k : ℕ) :=
  draws (weights U) 64 (first 64 q k false) q 0 0 0

theorem wide_eq (h : U ≠ 16) (s : Bool) : start U q k s = wide U q k := by
  unfold start wide first
  rw [row_eq (V := 64) (t := false) (.inr ⟨h,by decide⟩),
      row_eq (r := 1) (V := 64) (t := false) (.inr ⟨h,by decide⟩)]

theorem wide_le {n : ℕ} (h : U ≠ 16) (e : wide U q k ≤ n) : amount U q k ≤ n := by
  rw [amount,wide_eq h,wide_eq h,ceilQ]
  omega

theorem narrow_le {n x y : ℕ} (hx : start 16 q k true ≤ x) (hy : start 16 q k false ≤ y)
    (e : 3*x+5*y ≤ 8*n) : amount 16 q k ≤ n := by
  rw [amount,ceilQ]
  omega
set_option maxHeartbeats 10000000

theorem wide8_1 : wide 32 8 1 ≤ (Window.source7 1 8).mean * 2^48 ∧
    wide 64 8 1 ≤ (Window.source7 2 8).mean * 2^48 := by decide +kernel
theorem syn8_1 : start 16 8 1 true ≤ 4699584089257354890422634489254859001658 := by decide +kernel
theorem plain8_1 : start 16 8 1 false ≤ 4596599682027343644325855666248614631031 := by decide +kernel
theorem small8_1 : amount 16 8 1 ≤ (Window.source7 0 8).mean * 2^48 :=
  narrow_le syn8_1 plain8_1 (by decide +kernel)

theorem wide8_2 : wide 32 8 2 ≤ (Window.source7 1 8).sec * 2^16 ∧
    wide 64 8 2 ≤ (Window.source7 2 8).sec * 2^16 := by decide +kernel
theorem syn8_2 : start 16 8 2 true ≤ 12110816269766052514363111389878 := by decide +kernel
theorem plain8_2 : start 16 8 2 false ≤ 11395416206609786002790870173918 := by decide +kernel
theorem small8_2 : amount 16 8 2 ≤ (Window.source7 0 8).sec * 2^16 :=
  narrow_le syn8_2 plain8_2 (by decide +kernel)

open Local11 Window

theorem eight (hi : i < 3) :
    marginal (owners i) 8 1 ≤ Loss.units 200 (source7 i 8).mean ∧
    marginal (owners i) 8 2 ≤ Loss.units 232 (source7 i 8).sec := by
  apply ceilings_of hi
  · interval_cases i
    exacts [small8_1,wide_le (by decide : 32 ≠ 16) wide8_1.1,wide_le (by decide : 64 ≠ 16) wide8_1.2]
  · interval_cases i
    exacts [small8_2,wide_le (by decide : 32 ≠ 16) wide8_2.1,wide_le (by decide : 64 ≠ 16) wide8_2.2]

theorem live_of_rest
    (mom : ∀ i < 3, ∀ q, 9 ≤ q → q ≤ 28 →
      marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
      marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec)
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals :=
  Up.live_of_rest (fun i hi q lo up => by
    by_cases h : q = 8
    · subst q; exact eight hi
    · exact mom i hi q (by omega) up) loss

end
end Pair54.Row.Live.High.Local
