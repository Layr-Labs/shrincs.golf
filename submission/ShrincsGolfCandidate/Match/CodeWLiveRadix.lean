-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Decoded7
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! Read the packed score rows in base 2^384. The low 197 bits at each
position hold an output digit. Carries have to be excluded before a
right shift and mask, including at the boundary between two rows. -/

namespace Pair54.Row.Live.Radix
open Flow Fold Stripe Finset
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

def B : ℕ := 2^384
def get (x j : ℕ) := x / B^j % B
def Small (x : ℕ) := ∀ j, get x j < 2^197

theorem read (x j : ℕ) : takeBin x j 384 = get x j := by
  simp only [takeBin,get,B,Nat.shiftRight_eq_div_pow,← pow_mul,Nat.mul_comm 384]

@[simp] theorem get_zero (i : ℕ) : get 0 i = 0 := by simp [get]

theorem get_tail (x i : ℕ) : get (x/B) i = get x (i+1) := by
  rw [get,get,Nat.div_div_eq_div_mul,pow_succ']

theorem get_cons {x : ℕ} (h : x < B) (y : ℕ) :
    get (x+B*y) 0 = x ∧ (∀ i, get (x+B*y) (i+1) = get y i) := by
  refine ⟨by simp [get,Nat.mod_eq_of_lt h], fun i => ?_⟩
  rw [← get_tail,Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h,zero_add]

theorem get_sum {α : Type*} (S : Finset α) (a x : α → ℕ)
    (h : ∀ i, ∑ t ∈ S, a t * get (x t) i < B) (j : ℕ) :
    get (∑ t ∈ S, a t * x t) j = ∑ t ∈ S, a t * get (x t) j := by
  have decomp (z : α → ℕ) (t) :
      a t * z t = a t * get (z t) 0 + B * (a t * (z t/B)) := by
    simp only [get,pow_zero,Nat.div_one,mul_left_comm B (a t),← mul_add,Nat.mod_add_div]
  induction j generalizing x with
  | zero =>
    simp_rw [decomp x,sum_add_distrib,← mul_sum]
    exact (get_cons (h 0) _).1
  | succ j ih =>
    conv_lhs => simp only [decomp x,sum_add_distrib,← mul_sum]
    rw [(get_cons (h 0) _).2]
    simp_rw [← get_tail]
    exact ih _ fun i => by simp only [get_tail]; exact h _

theorem get_pair (c x d y : ℕ)
    (h : ∀ i, c * get x i + d * get y i < B) (j : ℕ) :
    get (c*x+d*y) j = c*get x j+d*get y j := by
  have e := get_sum (univ : Finset (Fin 2)) ![c,d] ![x,y]
    (by simpa [Fin.sum_univ_two] using h) j
  simpa [Fin.sum_univ_two] using e

theorem get_bitand (x y i : ℕ) : get (x &&& y) i = get x i &&& get y i := by
  simp only [get,B,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,← Nat.and_two_pow_sub_one_eq_mod]
  ac_rfl

theorem get_mask (n i : ℕ) : get (mask n) i = if i < n then 2^197-1 else 0 := by
  have formula (m : ℕ) : mask m = (∑ j ∈ range m, B ^ j) * (2^197-1) := by
    rw [Nat.geomSum_eq (by decide : 2 ≤ B),mask,B,← pow_mul]
  induction n generalizing i with
  | zero => simp [formula]
  | succ n ih =>
    have more : mask (n+1) = 2^197-1+B*mask n := by
      rw [formula,formula,sum_range_succ']
      rw [show (∑ j ∈ range n, B ^ (j+1)) = B * ∑ j ∈ range n, B ^ j by rw [mul_sum]; exact sum_congr rfl fun _ _ => pow_succ' _ _,pow_zero]
      ring
    rw [more]
    have e := get_cons (by decide : 2^197-1 < B) (mask n)
    cases i with
    | zero => rw [e.1,if_pos (Nat.zero_lt_succ _)]
    | succ i => simp only [e.2,ih,Nat.succ_lt_succ_iff]

theorem cut (n x i : ℕ) :
    get (x &&& mask n) i = if i < n then get x i % 2^197 else 0 := by
  rw [get_bitand,get_mask]
  split <;> simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.and_zero]

theorem down_get (n x s i : ℕ) (hs : s ≤ 187) :
    get (down (mask n) x s) i = if i < n then get x i / 2^s % 2^197 else 0 := by
  change get ((x >>> s) &&& mask n) i = _
  rw [cut]
  congr 1
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [mul_comm (2^s),Nat.mod_mod_of_dvd _ (show 2^197 ∣ B from pow_dvd_pow _ (by decide : 197 ≤ 384)),
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x / B^i % B)]
  rw [Nat.mod_mod_of_dvd _ (show 2^s * 2^197 ∣ B by
    rw [← pow_add]; exact pow_dvd_pow 2 (by omega : s+197 ≤ 384))]

theorem small_down (n x s : ℕ) : Small (down (mask n) x s) := by
  intro i
  change get ((x >>> s) &&& mask n) i < _
  rw [cut]
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem drop (n x i : ℕ) : get (x >>> (384*n)) i = get x (n+i) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,get,get,Nat.div_div_eq_div_mul,pow_add]
  rfl

theorem small_zero : Small 0 := by intro i; rw [get_zero]; decide

theorem split_num (x : ℕ) : x = get x 0 + B*(x/B) := by
  simp only [get,pow_zero,Nat.div_one,Nat.mod_add_div]

def coeff (x y j : ℕ) := ∑ i ∈ range (j+1), get x i * get y (j-i)

theorem coeff_succ (x y j : ℕ) :
    coeff x y (j+1) = get x 0 * get y (j+1) + coeff (x/B) y j := by
  rw [coeff,coeff,sum_range_succ',add_comm]
  simp only [get_tail,Nat.sub_zero,Nat.add_sub_add_right]

theorem get_shift (x i : ℕ) : get (B*x) i = if i = 0 then 0 else get x (i-1) := by
  have e := get_cons (by decide : 0 < B) x
  cases i with
  | zero => simpa only [zero_add,if_true] using e.1
  | succ i => simpa using e.2 i

theorem get_mul (x y : ℕ) (h : ∀ i, coeff x y i < B) (j : ℕ) :
    get (x*y) j = coeff x y j := by
  induction x using Nat.strong_induction_on generalizing j with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz,coeff]
    have hx : x/B < x := Nat.div_lt_self (by omega) (by decide)
    have ex : x*y = get x 0*y+B*(x/B*y) := by
      rw [← mul_assoc,← add_mul,← split_num]
    have low (i : ℕ) : get x 0 * get y i ≤ coeff x y i := by
      cases i with
      | zero => simp [coeff]
      | succ i => rw [coeff_succ]; omega
    have tail (i : ℕ) : coeff (x/B) y i < B := by
      have hh := h (i+1)
      rw [coeff_succ] at hh
      omega
    have e : ∀ i, get x 0 * get y i + 1 * get (B*(x/B*y)) i < B := by
      intro i
      rw [one_mul,get_shift]
      split
      · rw [add_zero]; exact (low i).trans_lt (h i)
      · rename_i hi
        rw [ih _ hx tail]
        have hi' := h i
        obtain _|i := i
        · contradiction
        rw [coeff_succ] at hi'
        exact hi'
    rw [ex,← one_mul (B*_),(get_pair _ _ _ _ e),one_mul,get_shift]
    cases j with
    | zero => simp [coeff]
    | succ j => simp [ih _ hx tail,coeff_succ]

/-- Exactly n output positions, with 197 bits available at each one. -/
def RowOk (n x : ℕ) := Small x ∧ x < B^n

theorem row_zero (n : ℕ) : RowOk n 0 :=
  ⟨small_zero,pow_pos (by decide : 0 < B) _⟩

theorem row_tail {n x : ℕ} (h : RowOk n x) (j : ℕ) (hj : n ≤ j) : get x j = 0 := by
  rw [get,Nat.div_eq_of_lt (h.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < B) hj)),
    Nat.zero_mod]

theorem row_down (n x s : ℕ) : RowOk n (down (mask n) x s) := by
  refine ⟨small_down _ _ _,?_⟩
  have h : mask n < B^n := by
    have d : 2^197-1 ≤ B-1 := by decide
    unfold mask
    rw [pow_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ d)
      (lt_of_le_of_lt (Nat.div_mul_le_self (B^n-1) (B-1))
        (Nat.sub_lt (pow_pos (by decide : 0 < B) _) (by decide)))
  exact Nat.and_le_right.trans_lt h

theorem get_cat {n x : ℕ} (h : x < B^n) (y i : ℕ) :
    get (x + (y <<< (384*n))) i = if i < n then get x i else get y (i-n) := by
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm y]
  change get (x+B^n*y) i = _
  split
  next hi =>
    rw [get,get,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← pow_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd (show B^(i+1) ∣ B^n*y from ?_),add_zero,Nat.mod_mod]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  next hi =>
    have e : B^i = B^n * B^(i-n) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [get,get,e,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _
      (pow_pos (by decide : 0 < B) _),Nat.div_eq_of_lt h,zero_add]

def join (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  (List.range k).foldr (fun j t => f j + (t <<< (384*n))) 0

theorem join_spec {n : ℕ} {f : ℕ → ℕ} (k : ℕ) (h : ∀ i < k, RowOk n (f i)) :
    RowOk (n*k) (join n f k) ∧ ∀ b j, j < n →
      get (join n f k) (n*b+j) = if b < k then get (f b) j else 0 := by
  induction k generalizing f with
  | zero => simp [join,row_zero]
  | succ k ih =>
    let g := fun i => f (i+1)
    have e : join n f (k+1) = f 0 + (join n g k <<< (384*n)) := by
      simp only [join,List.range_succ_eq_map,List.foldr_cons,List.foldr_map,g]
    obtain ⟨hr,he⟩ := ih (f := g) (fun i hi => h _ (by omega))
    have z := h 0 (by omega)
    rw [e]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      rw [get_cat z.2]
      split
      · exact z.1 _
      · exact hr.1 _
    · rw [Nat.shiftLeft_eq,pow_mul,Nat.mul_succ,pow_add]
      exact lt_of_lt_of_le (Nat.add_lt_add_right z.2 _)
        (by change B^n + join n g k * B^n ≤ _; rw [add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr.2)
    · intro b j hj
      rw [get_cat z.2]
      cases b with
      | zero => simp [hj]
      | succ b =>
        rw [Nat.mul_succ,if_neg (by omega),show n*b+n+j-n = n*b+j by omega,he b j hj]
        simp only [g,Nat.succ_lt_succ_iff]

theorem mix7 {x y n j : ℕ} (hx : Small x) (hy : Small y) (hj : j < n) :
    get (down (mask n) (7*x+y) 3) j = (7*get x j + get y j)/8 := by
  have h (i) : 7 * get x i + 1 * get y i < B := by
    have := hx i
    have := hy i
    unfold B
    omega
  rw [down_get _ _ _ _ (by decide),if_pos hj,← one_mul y,get_pair _ _ _ _ h,one_mul,one_mul]
  apply Nat.mod_eq_of_lt
  have := hx j
  have := hy j
  omega

theorem roll_step {v : Rows} {n l a e b h j : ℕ} (hj : j < n) (hb : b < l+1-a)
    (ok : RowOk (n*(l+1-a)) (roll n l v a e h)) :
    get (roll n l v a e (h+1)) (n*b+j) =
      (7*get (roll n l v a e h) (n*b+j) + get (roll n l v a e h) (n*(b+1)+j))/8 := by
  let x := roll n l v a e h
  have z : Small (x >>> (384*n)) := fun i => by rw [drop]; exact ok.1 _
  have lt : n*b+j < n*(l+1-a) :=
    lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : n*b+j < n*(b+1)) (Nat.mul_le_mul_left n hb)
  change get (down _ (7*x+(x >>> (384*n))) 3) _ = _
  rw [mix7 ok.1 z lt,drop,Nat.mul_succ]
  rw [show n+(n*b+j) = n*b+n+j by omega]

theorem roll_ok {v : Rows} {n l a e : ℕ} (h : ℕ)
    (base : ∀ b < l+1-a, RowOk n (atH v a b e)) :
    RowOk (n*(l+1-a)) (roll n l v a e h) := by
  cases h with
  | zero => exact (join_spec _ base).1
  | succ h => exact row_down _ _ _

def advance (l a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,b => if b < l+1-a then f b else 0
  | h+1,b => if b < l+1-a then (7*advance l a f h b + advance l a f h (b+1))/8 else 0

theorem roll_read {v : Rows} {n l a e j : ℕ} (h b : ℕ) (hj : j < n)
    (base : ∀ b < l+1-a, RowOk n (atH v a b e)) :
    get (roll n l v a e h) (n*b+j) = advance l a (fun t => get (atH v a t e) j) h b := by
  induction h generalizing b with
  | zero => exact (join_spec _ base).2 b j hj
  | succ h ih =>
    rw [advance]
    split
    next hb => rw [roll_step hj hb (roll_ok h base),ih,ih]
    next hb => exact row_tail (roll_ok (h+1) base) _ ((Nat.mul_le_mul_left n (le_of_not_gt hb)).trans
      (Nat.le_add_right _ _))

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := rfl

theorem zip_sum (xs : List ℕ) (f : ℕ → ℕ → ℕ) (u : ℕ) :
    (xs.zipIdx u).foldr (fun p t => f p.1 p.2 + t) 0 =
      ∑ j ∈ range xs.length, f (xs.getD j 0) (u+j) := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldr_cons,List.length_cons,sum_range_succ',ih,add_comm]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some,add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show u+1+j = u+(j+1) by omega]

theorem choose_eq (n k : ℕ) : Flow.choose n k = n.choose k := by
  induction k with
  | zero => simp [Flow.choose]
  | succ k ih =>
    unfold Flow.choose at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      ← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def weight (o e : ℕ) := o.choose e * 7^(o-e)

theorem weight_sum (o : ℕ) : ∑ e ∈ range (o+1), weight o e = 2^(3*o) := by
  rw [pow_mul,show (2:ℕ)^3 = 1+7 by decide,add_pow]
  exact sum_congr rfl fun e _ => by simp [weight,mul_comm]

theorem get_avg {n s j : ℕ} (hj : j < n) (hs : s ≤ 187)
    {α : Type*} (S : Finset α) (a x : α → ℕ)
    (w : ∑ t ∈ S, a t ≤ 2^s) (ok : ∀ t ∈ S, Small (x t)) :
    get (down (mask n) (∑ t ∈ S, a t * x t) s) j =
      (∑ t ∈ S, a t * get (x t) j) / 2^s := by
  have bound (i) : ∑ t ∈ S, a t * get (x t) i < 2^197 * 2^s := by
    calc
      _ ≤ ∑ t ∈ S, a t * (2^197-1) := sum_le_sum fun t ht =>
        Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (ok t ht i))
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ 2^s * (2^197-1) := Nat.mul_le_mul_right _ w
      _ < _ := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have fine (i) : ∑ t ∈ S, a t * get (x t) i < B :=
    (bound i).trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega : 197+s ≤ 384))
  rw [down_get _ _ _ _ hs,if_pos hj,get_sum _ _ _ fine,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (bound j))]

def sweepAt (l a h o j : ℕ) (v : Rows) :=
  (∑ e ∈ range (o+1), weight o e *
    advance l a (fun b => get (atH v a b e) j) h 0) / 2^(3*o)

theorem sweep_read {v : Rows} {n l a h o j : ℕ} (hj : j < n) (ho : o ≤ 28)
    (base : ∀ e ≤ o, ∀ b < l+1-a, RowOk n (atH v a b e)) :
    get (sweep n l v h o a) j = sweepAt l a h o j v := by
  let f := fun e => roll n l v a e h &&& mask n
  have z : sweep n l v h o a =
      down (mask n) (∑ e ∈ range (o+1), weight o e * f e) (3*o) := by
    unfold sweep
    change down _ (((outs o).zipIdx 0).foldr (fun p t => p.1*f p.2+t) 0) _ = _
    rw [zip_sum _ (fun x i => x*f i)]
    simp only [outs,List.length_map,List.length_range,zero_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (mem_range.mp hi),
      Option.map_some,Option.getD_some,weight,choose_eq]
  have ok (e) (_ : e ∈ range (o+1)) : Small (f e) := by
    intro i
    rw [show f e = _ from rfl,cut]
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  rw [z,get_avg hj (by omega) _ _ _ (weight_sum o).le ok,sweepAt]
  congr 1
  refine sum_congr rfl fun e he => congrArg (weight o e * ·) ?_
  have use := base e (Nat.le_of_lt_succ (mem_range.mp he))
  unfold f
  rw [cut,if_pos hj,Nat.mod_eq_of_lt ((roll_ok h use).1 j)]
  simpa only [mul_zero,zero_add] using roll_read (h := h) 0 hj use

theorem sweep_ok (n l : ℕ) (v : Rows) (h o i : ℕ) :
    RowOk n (sweep n l v h o i) := row_down _ _ _

/-- Only the total mass of a law matters for the no-carry argument.
Each row can have any number of score digits per child. -/
def Budget (xs : List ℕ) :=
  ∀ j, (∑ i ∈ range xs.length, ∑ r ∈ range (j+1), get (xs.getD i 0) r) ≤ 2^176

def dots (xs : List ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range xs.length, ∑ r ∈ range (j+1), get (xs.getD i 0) r * f i (j-r)

theorem dot_bound {xs : List ℕ} {f : ℕ → ℕ} (money : Budget xs)
    (ok : ∀ i ∈ range xs.length, Small (f i)) (j : ℕ) :
    dots xs (fun i => get (f i)) j < 2^197 * 2^176 := by
  unfold dots
  refine lt_of_le_of_lt ?_ (show 2^176*(2^197-1) < 2^197*2^176 by decide)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (money j))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  exact sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (ok i hi _))

theorem dot_read {n j : ℕ} (hj : j < n) {xs : List ℕ} {f : ℕ → ℕ}
    (money : Budget xs) (ok : ∀ i ∈ range xs.length, Small (f i)) :
    get (down (mask n) (∑ i ∈ range xs.length, xs.getD i 0 * f i) 176) j =
      dots xs (fun i => get (f i)) j / 2^176 := by
  have bd (r) : (∑ i ∈ range xs.length, coeff (xs.getD i 0) (f i) r) < B :=
    (dot_bound money ok r).trans (by decide)
  have val (r) : (∑ i ∈ range xs.length, 1 * get (xs.getD i 0 * f i) r) =
      dots xs (fun i => get (f i)) r := by
    refine sum_congr rfl fun i hi => ?_
    rw [one_mul,get_mul _ _ (fun t => lt_of_le_of_lt
      (single_le_sum (f := fun k => coeff (xs.getD k 0) (f k) t) (fun _ _ => Nat.zero_le _) hi)
      (bd t))]
    rfl
  have u := get_sum (range xs.length) (fun _ => 1) (fun i => xs.getD i 0 * f i)
    (fun r => (val r).trans_lt (bd r)) j
  rw [val] at u
  simp only [one_mul] at u
  rw [down_get _ _ _ _ (by decide),if_pos hj,u,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr (dot_bound money ok j))]

theorem law_read {n j : ℕ} (hj : j < n) {xs : List ℕ} (money : Budget xs)
    (f : ℕ → ℕ) (ok : ∀ i, Small (f i)) :
    get (applyLaw (mask n) xs f) j = dots xs (fun i => get (f (i+1))) j / 2^176 := by
  change get (down _ ((xs.zipIdx 0).foldr (fun p t => p.1*f (p.2+1)+t) 0) _) _ = _
  rw [zip_sum _ (fun x i => x*f (i+1))]
  simp only [zero_add]
  exact dot_read (f := fun i => f (i+1)) hj money (fun _ _ => ok _)

def GridOk (n : ℕ) (v : Rows) := ∀ a b e, RowOk n (atH v a b e)

theorem at_cells (q l a b h : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hb : b < 8) :
    atH (cells q l f) a b h =
      if 0 < a ∧ a+b ≤ l ∧ a+b+h ≤ q then f a b h else 0 := by
  have ha : ix a b / 8 = a := by unfold ix; omega
  have he : ix a b % 8 = b := by unfold ix; omega
  simp only [atH,cells,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hi : ix a b < 8*(l+1)
  · rw [List.getElem?_range hi,Option.map_some,Option.getD_some,ha,he]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    split
    next bad =>
      unfold ix at bad
      rw [if_neg (by omega)]
      rfl
    next good =>
      unfold ix at good
      rw [List.getElem?_map]
      by_cases endpt : h < q+1-a-b
      · rw [List.getElem?_range endpt,if_pos (by omega)]
        rfl
      · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),if_neg (by omega)]
        rfl
  · rw [List.getElem?_eq_none (i := ix a b) (by rw [List.length_range]; omega)]
    unfold ix at hi
    rw [if_neg (by omega)]
    rfl

theorem grid_cells {q l n : ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (ok : ∀ a b h, RowOk n (f a b h)) : GridOk n (cells q l f) := by
  intro a b e
  simp only [atH,cells,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (List.range (8*(l+1)))[ix a b]? with
  | none => exact row_zero _
  | some i =>
    simp only [Option.map_some,Option.getD_some]
    split
    · exact row_zero _
    · rw [List.getElem?_map]
      cases (List.range (q+1-i/8-i%8))[e]? with
      | none => exact row_zero _
      | some _ => exact ok _ _ _

theorem step_ok (q l n : ℕ) (law v : Rows) : GridOk n (Stripe.step q l n law v) := by
  unfold Stripe.step
  apply grid_cells
  intro a b h
  simp only [force_eq,applyLaw]
  exact row_down _ _ _

def update (l a b h o j : ℕ) (law v : Rows) :=
  dots (law.getD (ix a b) []) (fun i r => sweepAt l (i+1) h o r v) j / 2^176

/-- Scalar formula at the exact floor positions of the deployed middle
transition. The same proof covers the shorter fork histogram. -/
theorem step_read {q l n a b h j : ℕ} {law v : Rows}
    (hq : q ≤ 28) (hb : b < 8) (hj : j < n)
    (ok : GridOk n v) (money : Budget (law.getD (ix a b) [])) :
    get (atH (Stripe.step q l n law v) a b h) j =
      if 0 < a ∧ a+b ≤ l ∧ a+b+h ≤ q then update l a b h (q-a-b-h) j law v else 0 := by
  rw [Stripe.step,at_cells _ _ _ _ _ _ hb]
  split
  · simp only [force_eq]
    rw [law_read hj money _ (fun _ => (sweep_ok _ _ _ _ _ _).1),update]
    apply congrArg (· / 2^176)
    unfold dots
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·)
      (sweep_read (by omega) (by omega) (fun _ _ _ _ => ok _ _ _))
  · exact get_zero _

theorem head_read {n j : ℕ} (hj : j < n) (xs : List ℕ) (f : ℕ → ℕ → ℕ)
    (money : Budget (xs.map (· >>> 8))) (ok : ∀ i e, Small (f i e)) :
    get (dotFast (mask n) xs f) j = dots (xs.map (· >>> 8))
      (fun i => get (f (xs.getD i 0 % 16) ((xs.getD i 0 >>> 4)%16))) j / 2^176 := by
  let g := fun i => f (xs.getD i 0 % 16) ((xs.getD i 0 >>> 4)%16)
  have e : dotFast (mask n) xs f =
      down (mask n) (∑ i ∈ range (xs.map (· >>> 8)).length, (xs.map (· >>> 8)).getD i 0 * g i) 176 := by
    simp only [dotFast,force_eq,List.length_map]
    congr 1
    let F := fun x : ℕ => (x >>> 8) * f (x%16) ((x >>> 4)%16)
    have z (ys : List ℕ) :
        ys.foldr (fun x t => F x + t) 0 = ∑ i ∈ range ys.length, F (ys.getD i 0) := by
      induction ys with
      | nil => simp
      | cons x ys ih =>
        rw [List.foldr_cons,List.length_cons,sum_range_succ',ih,add_comm]
        simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    refine (z xs).trans ?_
    apply sum_congr rfl
    intro i hi
    simp only [F,g,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem
      (mem_range.mp hi),Option.map_some,Option.getD_some]
  rw [e]
  exact dot_read (f := g) hj money fun _ _ => ok _ _

def rowCheck (n x : ℕ) := (x &&& mask n) == x

theorem row_sound {n x : ℕ} (h : rowCheck n x = true) : RowOk n x := by
  have e : down (mask n) x 0 = x := by
    change x >>> 0 &&& mask n = x
    rw [Nat.shiftRight_zero]
    exact beq_iff_eq.mp h
  exact e ▸ row_down n x 0

def gridCheck (n : ℕ) (v : Rows) := v.all (List.all · (rowCheck n))

theorem grid_sound {n : ℕ} {v : Rows} (h : gridCheck n v = true) : GridOk n v := by
  intro a b e
  simp only [atH,List.getD_eq_getElem?_getD]
  by_cases hb : ix a b < v.length
  · rw [List.getElem?_eq_getElem hb,Option.getD_some]
    by_cases he : e < v[ix a b].length
    · rw [List.getElem?_eq_getElem he,Option.getD_some]
      exact row_sound (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.getElem_mem hb))
        _ (List.getElem_mem he))
    · rw [List.getElem?_eq_none (by omega),Option.getD_none]
      exact row_zero _
  · rw [List.getElem?_eq_none (i := ix a b) (by omega)]
    exact row_zero _

def mass (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => mass x j + takeBin x j 384

def budgetCheck (xs : List ℕ) :=
  xs.all (fun x => decide (x < 2^(384*24))) &&
  decide ((xs.map (fun x => mass x 24)).sum ≤ 2^176)

theorem mass_eq (x n : ℕ) : mass x n = ∑ j ∈ range n, get x j := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass,ih,sum_range_succ,read]

theorem budget_sound {xs : List ℕ} (h : budgetCheck xs = true) : Budget xs := by
  obtain ⟨le,ok⟩ := Bool.and_eq_true_iff.mp h
  have limit (x : ℕ) (hx : x ∈ xs) (j : ℕ) :
      ∑ i ∈ range (j+1), get x i ≤ mass x 24 := by
    rw [mass_eq]
    rcases le_total (j+1) 24 with hl|hl
    · exact sum_le_sum_of_subset (range_mono hl)
    · apply le_of_eq
      symm
      refine sum_subset (range_mono hl) ?_
      intro i _ hi
      have b : x < B^24 := by
        rw [B,← pow_mul]
        exact of_decide_eq_true (List.all_eq_true.mp le x hx)
      rw [get,Nat.div_eq_of_lt (b.trans_le (Nat.pow_le_pow_right (by decide : B > 0)
        (not_lt.mp (mt mem_range.mpr hi)))),Nat.zero_mod]
  have sum_mass (ys : List ℕ) : ∑ i ∈ range ys.length, mass (ys.getD i 0) 24 =
      (ys.map fun x => mass x 24).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,← ih,add_comm]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  intro j
  refine le_trans ?_ (of_decide_eq_true ok)
  rw [← sum_mass]
  apply sum_le_sum
  intro i hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (mem_range.mp hi),Option.getD_some]
  exact limit _ (List.getElem_mem _) _

theorem law_sound {law : Rows} (h : law.all budgetCheck = true) (i : ℕ) :
    Budget (law.getD i []) := by
  apply budget_sound
  rw [List.getD_eq_getElem?_getD]
  by_cases e : i < law.length
  · rw [List.getElem?_eq_getElem e,Option.getD_some]
    exact List.all_eq_true.mp h _ (List.getElem_mem e)
  · rw [List.getElem?_eq_none (by omega)]
    rfl

end Pair54.Row.Live.Radix
