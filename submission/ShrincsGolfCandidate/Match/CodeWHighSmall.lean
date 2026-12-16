-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveBooks

/-! Free transitions for groups above the cutoff. The local coverage
factor is bounded by one, keeping the complete child distribution. -/
namespace Pair54.Row.Live.High
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {r : Fin 15} {q : ℕ}

def hits (r : Fin 15) : Pop :=
  if r.val = 0 then ![1,0,3,12] else if r.val = 1 then ![1,0,1,14] else ![1,0,0,7]

def free (r : Fin 15) (f : Pop → ℚ) (p : Pop) :=
  (∑ j, (hits r j : ℚ) * f (addClass p j)) / (2 ^ roundL r.val : ℚ)

theorem hit_count (hr : r.val < 14) (j : Fin 4) :
    population (fun x : Branch r => Mean.nt r.val 0 0 x.val) j = hits r j := by
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    revert j
    decide +kernel
  by_cases o : r.val = 1
  · obtain rfl : r = 1 := Fin.ext o
    revert j
    decide +kernel
  have sz : (if r.val < 14 then 2 ^ roundL r.val else 1) = 8 := by
    rw [if_pos hr,roundL,if_neg (by omega),if_pos hr]
    decide
  let e : Branch r ≃ Fin 8 := finCongr sz
  have middle : ∀ j : Fin 4, population (fun x : Fin 8 => Mean.nt 2 0 0 x.val) j =
      hits 2 j := by decide +kernel
  simp only [population,card_filter] at middle ⊢
  refine Eq.trans (Fintype.sum_equiv e _ _ ?_) ((middle j).trans ?_)
  · intro x
    have eq : Mean.ml (r.val+1) = Mean.ml (2+1) := by unfold Mean.ml; split_ifs <;> omega
    simp only [Mean.nt,eq]
    rfl
  · simp [hits,z,o]

theorem draw_free (hr : r.val < 14) : draw (dest (origin r)) = free r := by
  funext f p
  let g := fun x : Branch r => Mean.nt r.val 0 0 x.val
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  have sz : Fintype.card (Branch r) = 2 ^ roundL r.val := (Fintype.card_fin _).trans (if_pos hr)
  change umean (Branch r × Slot r) (fun x => f (addClass p (g x.1))) = _
  rw [umean_prod]
  simp only [umean_const]
  rw [umean,← Fintype.sum_fiberwise g,free,sz]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j _
  have fixed (v : {x // g x = j}) : g v.val = j := v.property
  simp only [fixed,sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype]
  rw [← hit_count hr]
  rfl

theorem transfer_nn (r : Fin 15) (c : Fin 4) (n : ℕ) {f : Pop → ℚ}
    (hf : ∀ p, 0 ≤ f p) : ∀ p, 0 ≤ (transfer r c)^[n] f p := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro p
    rw [iterate_succ_apply',transfer]
    exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (by positivity) (ih _)) (by positivity)

theorem free_step (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 14) (p : Pop)
    {f : Pop → ℚ} (hf : ∀ t, 0 ≤ f t) :
    step U s k r p f ≤ (free r)^[p 0 + p 1] (propagate r p f) 0 := by
  obtain ⟨κ,e⟩ := realize p (q := load p) rfl
  rw [← e,step,rankStep_zero U s hr κ,← rankLaw_eq U s hr κ]
  let _ : NeZero (if r.val < 14 then 2 ^ roundL r.val else 1) := ⟨by split <;> positivity⟩
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  let l := origin r
  let F := propagate r (population κ) f
  have hF : ∀ t, 0 ≤ F t := transfer_nn r 3 _ (transfer_nn r 2 _ hf)
  have cut := peel (dest l) (group κ) (fun _ => F) (fun _ _ _ _ => rfl)
  rw [umean_const,group_size,show draw (dest l) = free r from draw_free hr] at cut
  refine le_trans (umean_mono ?_) cut.le
  intro v
  have a := portion_bounds U s κ (bundle l v)
  have b : children κ l v = popAt (group κ) (dest l ∘ v) := by
    unfold children popAt
    funext j
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    simp only [branchStep,dest_eq l (v i) _ (mem_filter.mp hi).2,comp_apply]
  change propagate r (population κ) (fun t => portion U s r κ (bundle l v) ^ k * f t)
    (children κ l v) ≤ F (popAt (group κ) (dest l ∘ v))
  rw [propagate_mul,b]
  exact mul_le_of_le_one_left (hF _) (pow_le_one₀ a.1 a.2)

end
end Pair54.Row.Live.High

/-! Directed upper bounds at loads through seven. The next group is
strictly too small to open every leaf without its own owner. Thus the
retained digits suffice when we restore one unit per score. -/

namespace Pair54.Row.Live.High.Up
open ShrincsGolfCandidate.CodeW Finset Function Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
set_option maxRecDepth 16000
variable {r : Fin 15} {k q U a b e o i j : ℕ} {s : Bool}

abbrev Table := ℕ → ℕ → ℕ → ℕ
def ceilQ (x d : ℕ) := (x+(d-1))/d
def units (x : ℕ) := (x : ℚ)/2^248
def read (v : Table) (p : Pop) := units (v (p 0) (p 1) (p 2))

/-- The fourth count is implicit. Each argument of the recursive call
is reduced to a numeral, so paths reaching the same state share it. -/
def term (w x : ℕ) := if w = 0 then 0 else w*x

def draws (w : Pop) (d : ℕ) (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    ceilQ (term (w 0) (force (a+1) (fun u => f u b e)) +
      term (w 1) (force (b+1) (fun u => f a u e)) +
      term (w 2) (force (e+1) (f a b)) + w 3 * f a b e) d) n

def back (r : Fin 15) (v : Table) (h o : ℕ) : Table :=
  draws (traffic r 3) (2^roundL r.val)
    (draws (traffic r 2) (2^roundL r.val) v h) o

def plus (n : ℕ) (f : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun i x => Nat.add x (f i)) n

def upperDigits (n x : ℕ) := force x fun z =>
  n + (z % (Radix.B-1))

def tail {α : Type} (l : List α) := List.rec (motive := fun _ => List α) [] (fun _ z _ => z) l
def fetch {α : Type} (xs : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ => α) d (fun x _ _ => x) (Nat.rec xs (fun _ t => tail t) n)
def terminal (k : ℕ) : Table := fun a _ _ =>
  if a = 0 then 0 else upperDigits 79 (fetch (fetch (Radix.book k).base (ix a 0) []) 0 0) * 2^52
def pick (i j : ℕ) (xs : List ℕ) := List.rec (motive := fun _ => ℕ) 0 (fun x _ ih =>
  cond (Nat.beq (Nat.mod x 16) i) (cond (Nat.beq (Nat.mod (Nat.shiftRight x 4) 16) j)
    (Nat.shiftRight x 8) ih) ih) xs
def block (U k : ℕ) (s : Bool) (r : Fin 15) (a b i j : ℕ) :=
  if r.val < 2 then
    pick i j (fetch (if r.val = 0 then (Radix.book k).first else
      Radix.second U k s) (12*a+b) [])
  else if j = 0 then fetch (fetch (Radix.book k).law (ix a b) []) (i-1) 0 else 0

def dot (m : ℕ) (c : ℕ → ℕ → ℕ) (f : Table) :=
  ceilQ (plus (m+1) fun i => if i = 0 then 0 else
    plus (m+1-i) fun j => c i j * f i 0 j) (2^176)

def small (U q k : ℕ) (s : Bool) (r : Fin 15) (v : Table) : Table := fun a b e =>
  if a = 0 then 0 else force (q-(a+b+e)) fun o =>
    dot (a+b) (fun i j => upperDigits 24 (block U k s r a b i j)) (back r v e o)


def middle (q k n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) (terminal k) (fun _ f => small 32 q k false 2 f) n

def first (U q k : ℕ) (s : Bool) :=
  small U q k s 0 (small U q k s 1 (middle q k 12))

def start (U q k : ℕ) (s : Bool) :=
  draws (weights U) 64 (first U q k s) q 0 0 0

def price (U q k : ℕ) :=
  ceilQ (3*start U q k true+5*start U q k false) 8

theorem units_nn (x : ℕ) : 0 ≤ units x := by unfold units; positivity

theorem ceilQ_ok (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (x:ℚ)/d ≤ (ceilQ x d:ℚ) := by
  rw [div_le_iff₀ (by positivity)]
  have lt := Nat.lt_mul_div_succ (x+(d-1)) hd
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d] at lt
  exact_mod_cast (show x ≤ ceilQ x d*d by unfold ceilQ; omega)

theorem ceil_units (x : ℕ) {d : ℕ} (hd : 0 < d) :
    units x / d ≤ units (ceilQ x d) := by
  rw [units,div_right_comm]
  exact div_le_div_of_nonneg_right (ceilQ_ok x hd) (by positivity)

theorem unit_sum {α : Type} (S : Finset α) (w v : α → ℕ) :
    (∑ i ∈ S, (w i:ℚ) * units (v i)) = units (∑ i ∈ S, w i * v i) := by
  simp only [units,Nat.cast_sum,Nat.cast_mul,← mul_div_assoc,← sum_div]

theorem term_eq (w x : ℕ) : term w x = w*x := by unfold term; split <;> simp_all

theorem draws_step (w : Pop) (d : ℕ) (v : Table) (n : ℕ) (p : Pop) :
    draws w d v (n+1) (p 0) (p 1) (p 2) =
      ceilQ (∑ j, w j * draws w d v n (addClass p j 0) (addClass p j 1) (addClass p j 2)) d := by
  have h : p = Radix.state4 (p 0) (p 1) (p 2) (p 3) := by funext j; fin_cases j <;> rfl
  conv_rhs => rw [Fin.sum_univ_four,h,Radix.add0,Radix.add1,Radix.add2,Radix.add3]
  simp only [draws,term_eq,Radix.force_eq]
  rfl

theorem draws_ok (w : Pop) {d : ℕ} (hd : 0 < d) (v : Table) (n : ℕ)
    {f : Pop → ℚ} (h : ∀ p, f p ≤ read v p) (p : Pop) :
    (average w d)^[n] f p ≤ read (draws w d v n) p := by
  induction n generalizing p with
  | zero => exact h _
  | succ n ih =>
    rw [iterate_succ_apply',average,read,draws_step]
    refine le_trans ?_ (ceil_units _ hd)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← unit_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (by positivity)

theorem avg_eq (r : Fin 15) (c : Fin 4) :
    transfer r c = average (traffic r c) (2^roundL r.val) := by
  funext f p
  simp only [average,transfer,Nat.cast_pow,Nat.cast_ofNat]

theorem back_ok (r : Fin 15) (p : Pop) (v : Table) (t : Pop) :
    propagate r p (read v) t ≤ read (back r v (p 2) (p 3)) t := by
  simp only [propagate,avg_eq,back]
  exact draws_ok _ (by positivity) _ _ (draws_ok _ (by positivity) _ _ (fun _ => le_rfl)) _

theorem free_ok (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 14) (p : Pop) (v : Table) :
    step U s k r p (read v) ≤
      units (draws (hits r) (2^roundL r.val) (back r v (p 2) (p 3)) (p 0+p 1) 0 0 0) := by
  have fe : free r = average (hits r) (2^roundL r.val) := by
    funext f u
    simp only [average,free,Nat.cast_pow,Nat.cast_ofNat]
  refine (free_step U s k hr p (f := read v) (fun _ => units_nn _)).trans ?_
  rw [fe]
  exact draws_ok _ (by positivity) _ _ (back_ok r p v) 0

def Missing (v : Table) := ∀ b e, v 0 b e = 0

theorem draws_missing {w : Pop} (hw : w 0 = 0) {v : Table} (hv : Missing v)
    {d : ℕ} (hd : 0 < d) (n : ℕ) : Missing (draws w d v n) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro b e
    change draws w d v (n+1) (Radix.state4 0 b e 0 0) (Radix.state4 0 b e 0 1)
      (Radix.state4 0 b e 0 2) = 0
    rw [draws_step,Fin.sum_univ_four,Radix.add0,Radix.add1,Radix.add2,Radix.add3,hw]
    simp [Radix.state4,ih _ _,ceilQ,Nat.div_eq_of_lt (show d-1 < d by omega)]

theorem back_missing (r : Fin 15) {v : Table} (hv : Missing v) (h o : ℕ) :
    Missing (back r v h o) := by
  have z (c : Fin 4) : traffic r c 0 = 0 := by unfold traffic; split_ifs <;> rfl
  exact draws_missing (z 3) (draws_missing (z 2) hv (by positivity) h) (by positivity) o

theorem start_ok (U : ℕ) (v : Table) (n : ℕ) (p : Pop) :
    seed U (read v) n p ≤ read (draws (weights U) 64 v n) p := by
  have eq : seed U (read v) n = (average (weights U) 64)^[n] (read v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext t
      rw [seed,iterate_succ_apply',average,ih,Nat.cast_ofNat]
  rw [eq]
  exact draws_ok _ (by decide) _ _ (fun _ => le_rfl) _

theorem plus_eq (n : ℕ) (f : ℕ → ℕ) : plus n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl

open Radix (B get RowOk)

/-- Congruence modulo B-1 adds every digit. The sum fits strictly below
the modulus, including all 79 digits of a terminal row. -/
theorem sum_mod (n x : ℕ) (hx : x < B^n) :
    x % (B-1) = (∑ i ∈ range n, get x i) % (B-1) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at hx
    have le := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr hx
    have eq : B % (B-1) = 1 % (B-1) := by decide
    rw [sum_range_succ',add_comm]
    simp only [← Radix.get_tail]
    conv_lhs => lhs; rw [Radix.split_num x]
    rw [Nat.add_mod,Nat.mul_mod,eq,← Nat.mul_mod,one_mul,ih _ le,← Nat.add_mod]

theorem upper_eq {n x : ℕ} (hn : n ≤ 79) (h : RowOk n x) :
    upperDigits n x = ∑ i ∈ range n, (get x i + 1) := by
  have sm : ∑ i ∈ range n, get x i < B-1 := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 2^197) (fun i _ => (h.1 i).le)) ?_
    rw [sum_const,card_range,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hn).trans_lt (by decide)
  rw [upperDigits,Radix.force_eq,sum_mod n x h.2,Nat.mod_eq_of_lt sm,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,add_comm]

theorem fetch_eq {α : Type} (xs : List α) (n : ℕ) (d : α) : fetch xs n d = xs.getD n d := by
  have shift (m : ℕ) (r : List α) :
      Nat.rec (motive := fun _ => List α) r (fun _ t => tail t) (m+1) =
      Nat.rec (motive := fun _ => List α) (tail r) (fun _ t => tail t) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg tail ih
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    unfold fetch
    rw [shift]
    change fetch (tail xs) n d = _
    rw [ih]
    cases xs <;> rfl

theorem pick_eq (i j : ℕ) (xs : List ℕ) : pick i j xs = Radix.pick (i,j) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (cond (Nat.beq (x%16) i) (cond (Nat.beq ((x >>> 4)%16) j)
      (x >>> 8) (pick i j xs)) (pick i j xs)) = _
    rw [Radix.pick,ih]
    simp only [Radix.childKey,Prod.mk.injEq]
    by_cases h : x%16 = i
    · rw [h,Nat.beq_refl,cond_true]
      by_cases z : (x >>> 4)%16 = j
      · rw [z,Nat.beq_refl,cond_true,if_pos (by simp)]
      · rw [Bool.eq_false_iff.mpr (fun e => z (Nat.eq_of_beq_eq_true e)),cond_false,if_neg (by simp [z])]
    · rw [Bool.eq_false_iff.mpr (fun e => h (Nat.eq_of_beq_eq_true e)),cond_false,if_neg (by simp [h])]

theorem picked {xs : List ℕ} (i j : ℕ) :
    Radix.pick (i,j) xs = 0 ∨ ∃ x ∈ xs, Radix.pick (i,j) xs = x >>> 8 := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [Radix.pick]
    split
    · exact .inr ⟨x,List.mem_cons_self,rfl⟩
    · exact ih.imp_right fun ⟨y,h,e⟩ => ⟨y,List.mem_cons_of_mem _ h,e⟩

theorem head_ok {law : Rows} (val : Radix.validRows law = true) (good : Radix.GoodHead law)
    (hm : a+b ≤ 7) (i j : ℕ) : RowOk 24 (Radix.pick (i,j) (law.getD (12*a+b) [])) := by
  rcases picked (xs := law.getD (12*a+b) []) i j with z | ⟨x,hx,e⟩
  · rw [z]; exact Radix.row_zero _
  rw [e]
  have ok := Radix.valid_at val (a := a) (b := b) (by omega) (by omega)
  simp only [Radix.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨?_,(ok.2 x hx).2.2.2⟩
  intro u
  let ys := (law.getD (12*a+b) []).map (· >>> 8)
  obtain ⟨t,ht,et⟩ := List.getElem_of_mem (show x >>> 8 ∈ ys from List.mem_map.mpr ⟨x,hx,rfl⟩)
  have bd : (∑ l ∈ range ys.length, ∑ r ∈ range (u+1), get (ys.getD l 0) r) ≤ 2^176 :=
    good _ _
  have g : ys.getD t 0 = x >>> 8 := (List.getD_eq_getElem _ _ ht).trans et
  rw [← g]
  refine lt_of_le_of_lt ?_ (by decide : 2^176 < 2^197)
  refine le_trans ?_ ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)).trans bd)
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))

theorem block_row (U k : ℕ) (s : Bool) (r : Fin 15) (hm : a+b ≤ 7) (i j : ℕ) :
    RowOk 24 (block U k s r a b i j) := by
  simp only [block,fetch_eq,pick_eq]
  split
  · split
    · exact head_ok (Radix.first_valid k) (Radix.checked k).first hm i j
    · apply head_ok (Radix.second_valid U k s) _ hm
      unfold Radix.second
      split_ifs
      exacts [(Radix.checked k).synth,(Radix.checked k).raw,(Radix.checked k).wide]
  · split
    · exact (Radix.lengths hm k).2 _
    · exact Radix.row_zero _

open Local11.End15
theorem tag_lt (x : ℕ) : End.tag x < 79 := by
  let y := 2*1020^5/x^5
  have b : y.log2 < 158 := by
    by_cases z : y = 0
    · simp [z]
    · exact (Nat.log2_lt z).mpr ((Nat.div_le_self _ _).trans_lt (by decide))
  change y.log2 / 2 < 79
  omega

theorem terminal_ok (hk : k = 1 ∨ k = 2) (p : Pop) (hp : p 0 ≤ 7) :
    endpoint k p ≤ read (terminal k) p := by
  generalize hx : load p = m
  obtain ⟨κ,rfl⟩ := realize p hx
  let M := layer κ 0
  have cm : M.card = population κ 0 := rfl
  have end_eq : endpoint k (population κ) =
      umean (Fin m → PWL.SigL) fun h => Local11.finalShare M h ^ k := by
    rcases hk with rfl|rfl
    · simp only [pow_one]; exact Local11.End15.first M
    · simp only [pow_two]; exact (Local11.End15.second M).symm
  rw [end_eq,read,terminal,fetch_eq,fetch_eq]
  change _ ≤ units (if population κ 0 = 0 then 0 else upperDigits 79 (atH (Radix.book k).base (population κ 0) 0 0) * 2^52)
  have kn : k ≠ 0 := by omega
  by_cases z : population κ 0 = 0
  · have ze : M = ∅ := card_eq_zero.mp (cm.trans z)
    simp [z,End.final_eq,ze,End.hits,nU,U2,nQ_c0,zero_pow kn,umean_const,units]
  rw [if_neg z]
  have total (x : ℕ) :
      ((x:ℚ)/1020)^k * 2^196 =
      ∑ j ∈ range 79, (End.numerator j k x : ℚ) * 2^196 / 1020^k := by
    rw [sum_eq_single_of_mem (End.tag x) (mem_range.mpr (tag_lt x))]
    · by_cases zx : x = 0
      · simp [zx,End.numerator,zero_pow kn]
      · simp [End.numerator,zx,div_pow]; ring
    · intro j _ hj
      simp [End.numerator,Ne.symm hj]
  have sc (v : ℕ) : units (v*2^52) = (v:ℚ)/2^196 := by
    unfold units; push_cast; ring
  simp only [End.final_eq,sc,upper_eq (by decide : 79 ≤ 79) (Radix.grid_sound (Radix.checked k).base _ _ _),Nat.cast_sum,Nat.cast_add,Nat.cast_one]
  rw [le_div_iff₀ (by positivity),← umean_mul_right]
  simp only [total,umean_sum]
  apply sum_le_sum
  intro j hj
  refine le_trans (End.average_eq M (by omega) j k (by omega)).le ?_
  rw [cm,
    End.base_eq (by omega) (by omega) (by omega) (mem_range.mp hj)]
  have t := Nat.lt_floor_add_one
    ((↑(End.total (population κ 0) j k * 2^196 : ℕ) : ℚ) / ↑(1020^(population κ 0+k) : ℕ))
  rw [Nat.floor_div_eq_div] at t
  exact t.le

theorem block_ok (hu : Lane.Route U) (hk : k ≤ 2) (s : Bool) (hr : r.val < 14)
    (ha : 0 < a) (hm : a+b ≤ 7) (hi : 0 < i) (hj : i+j ≤ a+b) (d : ℕ) (hd : d < 24) :
    truncateCoeff (Live.coeff U s r a b k (⟨i,j⟩,d)) =
      Radix.get (block U k s r a b i j) d := by
  have hh := (Head.Strip.verified k hk).route hu
  simp only [block,pick_eq,fetch_eq]
  by_cases z : r.val < 2
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · exact hh.first a b ha (by omega) (by omega) i j hi (by omega) hj d hd
    · exact hh.later s a b ha (by omega) hm i j hi (by omega) hj d hd
  rw [Axis.digits U s hk r (by omega) hr a b ha hm i j hj d hd (by omega),if_neg z]
  split <;> first | rfl | exact (Radix.get_zero _).symm

theorem mass_ok (hu : Lane.Route U) (hk : k ≤ 2) (s : Bool) (hr : r.val < 14)
    (ha : 0 < a) (hm : a+b ≤ 7) (hi : 0 < i) (hj : i+j ≤ a+b) :
    (∑ d ∈ range 24, Live.coeff U s r a b k (⟨i,j⟩,d)) ≤
      (upperDigits 24 (block U k s r a b i j):ℚ)/2^176 := by
  rw [upper_eq (by decide) (block_row U k s r hm i j),Nat.cast_sum,sum_div]
  refine sum_le_sum fun d hd => ?_
  rw [← block_ok hu hk s hr ha hm hi hj d (mem_range.mp hd),Nat.cast_add,Nat.cast_one,
    le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

theorem step_dot (s : Bool) (hk : k ≠ 0) (hr : r.val < 14) (p : Pop) (f : Pop → ℚ) :
    step U s k r p f = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff U s r (p 0) (p 1) k i * propagate r p f (rebuild (p 0+p 1) i) := by
  generalize hx : load p = m
  obtain ⟨κ,rfl⟩ := realize p hx
  rw [step,rankStep_zero U s hr]
  refine Eq.trans ?_ (local_dot U s hr κ k (fun _ => propagate r (population κ) f))
  apply congrArg (rankLaw _ _ _ _ _)
  funext x t
  change propagate r (population κ) (fun u => x^k * f u) t = _
  rw [propagate_mul]
  split
  next h => rw [h,zero_pow hk,zero_mul]
  next => rfl

theorem dot_ok (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) (s : Bool) (hr : r.val < 14)
    (p : Pop) (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) {v : Table} (hv : Missing v) :
    step U s k r p (read v) ≤ units (dot (p 0+p 1)
      (fun i j => upperDigits 24 (block U k s r (p 0) (p 1) i j)) (back r v (p 2) (p 3))) := by
  rw [step_dot s (by omega) hr,Live.cells,sum_product,sum_sigma,dot,plus_eq]
  refine le_trans ?_ (ceil_units _ (by positivity))
  simp only [units,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_pow,sum_div]
  refine sum_le_sum fun i hi => ?_
  split
  next z =>
    subst i
    rw [Nat.cast_zero,zero_div,zero_div]
    refine sum_nonpos fun j hj => sum_nonpos fun d hd => ?_
    have b := back_ok r p v (rebuild (p 0+p 1) (⟨0,j⟩,d))
    have z := back_missing r hv (p 2) (p 3) 0 j
    have le : propagate r p (read v) (rebuild (p 0+p 1) (⟨0,j⟩,d)) ≤ 0 := by
      refine b.trans ?_
      change units (back r v (p 2) (p 3) 0 0 j) ≤ 0
      simp [z,units]
    obtain ⟨κ,h⟩ := realize p (q := load p) rfl
    have nn := (coeff_bounds U s hr κ k).1 (⟨0,j⟩,d)
    rw [h] at nn
    exact mul_nonpos_of_nonneg_of_nonpos nn le
  next pos =>
    simp only [plus_eq,Nat.cast_sum,Nat.cast_mul,sum_div]
    refine sum_le_sum fun j hj => ?_
    have lt := mem_range.mp hi
    have lt' := mem_range.mp hj
    let u : Pop := ![i,0,j,p 0+p 1-i-j]
    have eq (d : ℕ) : rebuild (p 0+p 1) (⟨i,j⟩,d) = u := rfl
    simp only [eq,← sum_mul]
    have nn : 0 ≤ propagate r p (read v) u :=
      transfer_nn r 3 _ (transfer_nn r 2 _ (fun _ => units_nn _)) _
    refine (mul_le_mul (mass_ok hu (by omega : k ≤ 2) s hr ha hm
      (by omega : 0 < i) (by omega : i+j ≤ p 0+p 1)) (back_ok r p v u) nn (div_nonneg (Nat.cast_nonneg _) (by positivity))).trans ?_
    change _ * units (back r v (p 2) (p 3) i 0 j) ≤ _
    rw [units]
    exact le_of_eq (by rw [div_mul_div_comm,div_div,mul_comm (2^176 : ℚ)])

theorem small_ok (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) (s : Bool)
    (hr : r.val < 14) (hq : q ≤ 7) (p : Pop) (hp : load p = q) {v : Table} (hv : Missing v) :
    step U s k r p (read v) ≤ read (small U q k s r v) p := by
  rw [load,Fin.sum_univ_four] at hp
  rw [read,small]
  split
  next z =>
    rw [empty hr (by omega) z (by
      unfold roundL; split_ifs <;> omega)]
    exact units_nn _
  next nz =>
    rw [Radix.force_eq,show q - (p 0 + p 1 + p 2) = p 3 by omega]
    exact dot_ok hu hk s hr p (by omega) (by omega) hv

theorem middle_small (U : ℕ) (s : Bool) (lo : 2 ≤ r.val) (hr : r.val < 14) (v : Table) :
    small U q k s r v = small 32 q k false 2 v := by
  have tr (c : Fin 4) : traffic r c = traffic 2 c := by
    simp [traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
  have wd : roundL r.val = roundL 2 := Axis.width ⟨lo,hr⟩
  have w (a b i j : ℕ) : block U k s r a b i j = block 32 k false 2 a b i j := by
    rw [block,if_neg (by omega)]
    rfl
  funext a b e
  simp only [small,back,tr,wd,w]
  rfl

theorem small_missing (U q k : ℕ) (s : Bool) (r : Fin 15) (v : Table) :
    Missing (small U q k s r v) := by
  intro b e
  rfl

theorem middle_missing (q k n : ℕ) : Missing (middle q k n) := by
  cases n
  · intro _ _; rfl
  · exact small_missing _ _ _ _ _ _

def vector (U q k : ℕ) (s : Bool) (n : ℕ) :=
  if n = 0 then first U q k s
  else if n = 1 then small U q k s 1 (middle q k 12)
  else middle q k (14-n)

theorem envelope (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) (hq : q ≤ 7) (s : Bool) :
    Envelope U q k s (fun n => read (vector U q k s n)) := by
  constructor
  · intro p hp
    rw [load,Fin.sum_univ_four] at hp
    exact terminal_ok hk p (by omega)
  intro r hr p hp
  right
  split
  · exact units_nn _
  suffices step U s k r p (read (vector U q k s (r.val+1))) ≤ read (vector U q k s r.val) p from this
  by_cases z : r.val = 0
  · obtain rfl : r = 0 := Fin.ext z
    exact small_ok hu hk s (by decide : (0 : Fin 15).val < 14) hq p hp (small_missing _ _ _ _ _ _)
  by_cases h : r.val = 1
  · obtain rfl : r = 1 := Fin.ext h
    change step U s k 1 p (read (middle q k 12)) ≤
      read (small U q k s 1 (middle q k 12)) p
    exact small_ok hu hk s (by decide) hq p hp (middle_missing _ _ _)
  have l : 2 ≤ r.val := by omega
  have E (n : ℕ) (hn : 2 ≤ n) : vector U q k s n = middle q k (14-n) := by
    rw [vector,if_neg (by omega),if_neg (by omega)]
  rw [E _ l,E _ (by omega), show 14-r.val = (14-(r.val+1))+1 by omega]
  let v := middle q k (14-(r.val+1))
  change step U s k r p (read v) ≤ read (small 32 q k false 2 v) p
  rw [← middle_small U s l hr v]
  exact small_ok hu hk s hr hq p hp (middle_missing _ _ _)

theorem marginal_price (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) (hq : q ≤ 7) :
    marginal U q k ≤ units (price U q k) := by
  refine (marginal_le hu hk (v := fun s n => read (vector U q k s n))
    (envelope hu hk hq)).trans ?_
  have est (s : Bool) : seed U (read (vector U q k s 0)) q 0 ≤ units (start U q k s) :=
    start_ok U (first U q k s) q 0
  rw [mix,price]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (est true) (by norm_num))
    (mul_le_mul_of_nonneg_left (est false) (by norm_num))) (by norm_num)) ?_
  refine le_trans ?_ (ceil_units _ (by decide))
  simp only [units,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_div_assoc,add_div,le_refl]

def Good (i q k : ℕ) :=
  price (owners i) q k ≤
    if k = 1 then (Window.source7 i q).mean * 2^48 else (Window.source7 i q).sec * 2^16
instance (i q k : ℕ) : Decidable (Good i q k) := by unfold Good; infer_instance

theorem ceilings_of (hi : i < 3) (hq : q ≤ 7) (h1 : Good i q 1) (h2 : Good i q 2) :
    marginal (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec := by
  have shift {b n d x : ℕ} (e : b+d=248) (h : x ≤ n*2^d) :
      units x ≤ Loss.units b n := by
    rw [units,Loss.units,← e,pow_add]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_mul_right _ _ (by positivity)]
  exact ⟨(marginal_price (PWK.owner_route hi) (.inl rfl) hq).trans (shift (d := 48) rfl h1),
    (marginal_price (PWK.owner_route hi) (.inr rfl) hq).trans (shift (d := 16) rfl h2)⟩

set_option maxHeartbeats 3000000
theorem price4_2 : Good 0 4 2 ∧ Good 1 4 2 ∧ Good 2 4 2 := by decide +kernel
theorem price4_1 : Good 0 4 1 ∧ Good 1 4 1 ∧ Good 2 4 1 := by decide +kernel
theorem price2_2 : Good 0 2 2 ∧ Good 1 2 2 ∧ Good 2 2 2 := by decide +kernel
theorem price2_1 : Good 0 2 1 ∧ Good 1 2 1 ∧ Good 2 2 1 := by decide +kernel
theorem price3_2 : Good 0 3 2 ∧ Good 1 3 2 ∧ Good 2 3 2 := by decide +kernel
theorem price3_1 : Good 0 3 1 ∧ Good 1 3 1 ∧ Good 2 3 1 := by decide +kernel
theorem price5_2 : Good 0 5 2 ∧ Good 1 5 2 ∧ Good 2 5 2 := by decide +kernel
theorem price5_1 : Good 0 5 1 ∧ Good 1 5 1 ∧ Good 2 5 1 := by decide +kernel
theorem price6_2 : Good 0 6 2 ∧ Good 1 6 2 ∧ Good 2 6 2 := by decide +kernel
theorem price6_1 : Good 0 6 1 ∧ Good 1 6 1 ∧ Good 2 6 1 := by decide +kernel
theorem price7_2 : Good 0 7 2 ∧ Good 1 7 2 ∧ Good 2 7 2 := by decide +kernel
theorem price7_1 : Good 0 7 1 ∧ Good 1 7 1 ∧ Good 2 7 1 := by decide +kernel

theorem good (hi : i < 3) (lo : 2 ≤ q) (hq : q ≤ 7) (hk : k = 1 ∨ k = 2) : Good i q k := by
  have h : Good 0 q k ∧ Good 1 q k ∧ Good 2 q k := by
    rcases hk with rfl|rfl <;> interval_cases q
    exacts [price2_1,price3_1,price4_1,price5_1,price6_1,price7_1,
      price2_2,price3_2,price4_2,price5_2,price6_2,price7_2]
  interval_cases i
  exacts [h.1,h.2.1,h.2.2]

theorem ceilings (hi : i < 3) (lo : 2 ≤ q) (hq : q ≤ 7) :
    marginal (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  ceilings_of hi hq (good hi lo hq (.inl rfl)) (good hi lo hq (.inr rfl))

open Local11 Window

/-- Combine the small loads with the remaining moments and loss counts. -/
theorem live_of_rest
    (mom : ∀ i < 3, ∀ q, 8 ≤ q → q ≤ 28 →
      marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
      marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec)
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals :=
  Head.Strip.live_of_moments_counts (fun i hi q lo up => by
    by_cases small : q ≤ 7
    · exact ceilings hi lo small
    · exact mom i hi q (by omega) up) loss

end
end Pair54.Row.Live.High.Up
