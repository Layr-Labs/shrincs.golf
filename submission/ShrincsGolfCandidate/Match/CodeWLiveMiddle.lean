-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveBins
import ShrincsGolfCandidate.Match.CodeWHighStep
namespace Pair54.Row.Live.Radix
open Flow Finset Function ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

/-! At middle rounds, an outside visitor moves to the low class with
probability 1/8. All outside draws use one common denominator. -/
def outsideSum (o : ℕ) (f : ℕ → ℚ) := ∑ e ∈ range (o+1), (weight o e : ℚ) * f e

theorem outside_step (o : ℕ) (f : ℕ → ℚ) :
    outsideSum (o+1) f = outsideSum o (fun e => f (e+1)) + 7 * outsideSum o f := by
  have middle (i : ℕ) (hi : i < o) :
      weight (o+1) (i+1) = weight o i + 7 * weight o (i+1) := by
    unfold weight
    rw [Nat.choose_succ_succ,Nat.add_sub_add_right]
    conv_lhs => rw [show o-i = o-(i+1)+1 by omega,pow_succ]
    rw [show o-i = o-(i+1)+1 by omega,pow_succ]
    ring
  unfold outsideSum
  rw [sum_range_succ',sum_range_succ (n := o),sum_range_succ (n := o),
    sum_range_succ' (n := o),mul_add,mul_sum]
  have z : weight (o+1) 0 = 7 * weight o 0 := by simp [weight,pow_succ',Nat.choose_zero_right]
  rw [z,Nat.cast_mul]
  have eq : (∑ i ∈ range o, (weight (o+1) (i+1) : ℚ) * f (i+1)) =
      (∑ i ∈ range o, (weight o i : ℚ) * f (i+1)) +
      ∑ i ∈ range o, 7 * ((weight o (i+1) : ℚ) * f (i+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [middle i (mem_range.mp hi)]
    push_cast
    ring
  rw [eq]
  simp only [weight,Nat.choose_self,Nat.sub_self,pow_zero,mul_one]
  push_cast
  ring

def state4 (a b e t : ℕ) : Pop := ![a,b,e,t]

theorem add1 (a b e t : ℕ) :
    addClass (state4 a b e t) 1 = state4 a (b+1) e t := by
  funext i; fin_cases i <;> simp [addClass,state4,add_comm]
theorem add2 (a b e t : ℕ) :
    addClass (state4 a b e t) 2 = state4 a b (e+1) t := by
  funext i; fin_cases i <;> simp [addClass,state4,add_comm]
theorem add3 (a b e t : ℕ) :
    addClass (state4 a b e t) 3 = state4 a b e (t+1) := by
  funext i; fin_cases i <;> simp [addClass,state4,add_comm]

variable {r : Fin 15}

theorem middle_out (lo : 2 ≤ r.val) (hi : r.val < 14) (o a b e t : ℕ) (f : Pop → ℚ) :
    (transfer r 3)^[o] f (state4 a b e t) =
      outsideSum o (fun i => f (state4 a b (e+i) (t+o-i))) / 2^(3*o) := by
  induction o generalizing e t with
  | zero => simp [outsideSum,weight]
  | succ o ih =>
    rw [iterate_succ_apply',transfer,Fin.sum_univ_four]
    simp only [traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega,if_false,roundL,
      show (3 : Fin 4) ≠ 2 by decide,show ¬r.val < 2 by omega, hi,if_true]
    rw [show (![0,0,1,7] : Pop) 2 = 1 by rfl,show (![0,0,1,7] : Pop) 3 = 7 by rfl]
    norm_num
    rw [add2,add3,ih,ih,outside_step]
    have eq (g h : ℕ → ℚ) (p : ∀ i ≤ o, g i = h i) : outsideSum o g = outsideSum o h :=
      sum_congr rfl fun i h => congrArg (_ * ·) (p i (by simpa using h))
    rw [eq (fun i => f (state4 a b (e+1+i) (t+o-i)))
      (fun i => f (state4 a b (e+(i+1)) (t+(o+1)-(i+1))))
      (fun i _ => by rw [show e+1+i=e+(i+1) by omega, show t+o-i=t+(o+1)-(i+1) by omega]),
      show t+1+o=t+(o+1) by omega,Nat.mul_succ,pow_add]
    ring

theorem outside_error (o E : ℕ) (f : ℕ → ℚ) (v : ℕ → ℕ)
    (h : ∀ i ≤ o, bracket (f i) (v i) E) :
    bracket (outsideSum o f / 2^(3*o))
      ((∑ i ∈ range (o+1), weight o i * v i)/2^(3*o)) (E+1) := by
  let x := ∑ i ∈ range (o+1), weight o i * v i
  have pos : (0:ℚ) < 2^(3*o) := by positivity
  have lo : (x : ℚ) ≤ outsideSum o f := by
    unfold x outsideSum
    push_cast
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (by simpa using hi)).1
      (Nat.cast_nonneg _)
  have hi : outsideSum o f ≤ (x : ℚ) + 2^(3*o)*E := by
    have mass : (∑ i ∈ range (o+1), (weight o i : ℚ)) = 2^(3*o) := by
      exact_mod_cast weight_sum o
    unfold x outsideSum
    push_cast
    rw [← mass,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h i (by simpa using hi)).2 (Nat.cast_nonneg _)
  have eq : ⌊(x:ℚ)/2^(3*o)⌋₊ = x / 2^(3*o) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.floor_div_eq_div (K := ℚ) x (2^(3*o)))
  have down := floor_bracket ((x:ℚ)/2^(3*o)) (by positivity)
  rw [eq] at down
  refine ⟨down.1.trans (div_le_div_of_nonneg_right lo pos.le),?_⟩
  apply le_trans (div_le_div_of_nonneg_right hi pos.le)
  rw [add_div,mul_comm (2^(3*o):ℚ),mul_div_cancel_right₀ _ pos.ne']
  have := down.2
  push_cast at this ⊢
  change _ ≤ (↑(x / 2^(3*o)) : ℚ) + _
  linarith only [this]

/-- Outside and low traffic preserve the target owner count. The low
traffic multiplies the number of group-only visitors by the polynomial
7+X. Drop the continuation as soon as the group exceeds its limit. -/
def lookup (l j : ℕ) (v : Rows) (p : Pop) :=
  if p 1 < l+1-p 0 then get (atH v (p 0) (p 1) (p 2)) j else 0

theorem low_eq (lo : 2 ≤ r.val) (hi : r.val < 14) (l j : ℕ) (v : Rows) (h a b e t : ℕ) :
    (roundedBackground r 2)^[h] (lookup l j v) (state4 a b e t) =
      advance l a (fun u => get (atH v a u e) j) h b := by
  induction h generalizing b t with
  | zero => rfl
  | succ h ih =>
    have step_low (g : Pop → ℕ) (u : Pop) : roundedBackground r 2 g u =
        (7*g (addClass u 3)+g (addClass u 1))/8 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      have tr : traffic r 2 = ![0,1,0,7] := by simp [traffic,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega]
      have size : roundL r.val = 3 := by simp [roundL,show ¬r.val < 2 by omega,hi]
      rw [tr,size,show (![0,1,0,7] : Pop) 2 = 0 by rfl,show (![0,1,0,7] : Pop) 3 = 7 by rfl]
      norm_num
      rw [add_comm]
    rw [iterate_succ_apply',step_low]
    rw [add1,add3,ih,ih]
    by_cases active : b < l+1-a
    · rw [advance,if_pos active]
    · have off (c : ℕ) (hc : b ≤ c) :
          advance l a (fun u => get (atH v a u e) j) h c = 0 := by
        cases h <;> rw [advance,if_neg (by omega)]
      rw [advance,if_neg active,off _ (by omega),off _ (by omega)]

theorem low_error (lo : 2 ≤ r.val) (hi : r.val < 14) (l j : ℕ) (v : Rows)
    (E h a b e t : ℕ) (f : Pop → ℚ)
    (est : ∀ p, load p = a+b+e+t+h → bracket (f p) (lookup l j v p) E) :
    bracket ((transfer r 2)^[h] f (state4 a b e t))
      (advance l a (fun u => get (atH v a u e) j) h b) (E+h) := by
  have eq : transfer r 2 = average (traffic r 2) (2 ^ roundL r.val) := by
    funext g p
    simp only [transfer,average,Nat.cast_pow,Nat.cast_ofNat]
  rw [← low_eq lo hi _ _ _ _ _ _ _ t,eq]
  apply iterate_error _ (by positivity) (traffic_load hi 2)
  simpa [load,state4,Fin.sum_univ_four] using est

theorem sweep_error (lo : 2 ≤ r.val) (hi : r.val < 14) (l j : ℕ) (v : Rows)
    (E a t : ℕ) (p : Pop) (f : Pop → ℚ)
    (est : ∀ u, load u = a+t+p 3+p 2 → bracket (f u) (lookup l j v u) E) :
    bracket (propagate r p f (state4 a 0 0 t)) (sweepAt l a (p 2) (p 3) j v) (E+p 2+1) := by
  rw [propagate,middle_out lo hi,sweepAt]
  apply outside_error
  intro i hi'
  rw [zero_add]
  apply low_error lo hi
  intro u hu
  exact est u (by omega)

def NoOwn (v : Rows) := ∀ b < 8, ∀ e, atH v 0 b e = 0

theorem no_cells (q : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : NoOwn (Flow.cells q 7 f) := by
  intro b hb e
  rw [at_cells _ _ _ _ _ _ hb, if_neg (by omega)]

theorem no_mid (q k t : ℕ) : NoOwn (mid q k t) := by
  cases t with
  | zero => rw [mid,iterate]; exact no_cells _ _
  | succ t => rw [mid,iterate,Stripe.step]; exact no_cells _ _

theorem no_sweep {v : Rows} (nv : NoOwn v) (h o j : ℕ) : sweepAt 7 0 h o j v = 0 := by
  have z (e h b : ℕ) : advance 7 0 (fun u => get (atH v 0 u e) j) h b = 0 := by
    induction h generalizing b with
    | zero =>
      rw [advance]
      split
      next t => rw [nv b (by omega) e,get_zero]
      next => rfl
    | succ h ih => simp [advance,ih]
  simp [sweepAt,z]

/-- Local coefficient interface. The arguments to f are the child
owner count, extra low count and score. On the right no child has a
low-only hit, since the low mask has just one matching leaf. -/
def MiddleLaw (U k : ℕ) (s : Bool) : Prop :=
  ∀ r : Fin 15, 2 ≤ r.val → r.val < 14 → ∀ a b, 0 < a → a+b ≤ 7 →
    ∀ j < 79, ∀ f : Cell → ℕ, (∀ i, j < i.2 → f i = 0) →
      (∀ d, f (⟨0,0⟩,d) = 0) →
      roundedDot (Live.cells (a+b)) (Live.coeff U s r a b k) f =
        dots ((book k).law.getD (ix a b) []) (fun i d => f (⟨i+1,0⟩,j-d)) j / 2^176

variable {U k j q E : ℕ} {s : Bool} {v : Rows}

theorem middle_active (lo : 2 ≤ r.val) (hi : r.val < 14) (law : MiddleLaw U k s) (nv : NoOwn v)
    (hj : j < 79) (κ : State q) (ha : 0 < population κ 0)
    (hm : population κ 0 + population κ 1 ≤ 7)
    (F : ℕ → Pop → ℚ) (ok : ∀ d p, 0 ≤ F d p ∧ F d p ≤ 2^196)
    (drop : ∀ d > j, ∀ p, F d p = 0)
    (est : ∀ d ≤ j, ∀ p, load p = q → bracket (F d p) (lookup 7 (j-d) v p) E) :
    let p := population κ
    bracket (localStep U s r κ fun x t => x^k * F (fine r p x) t)
      (update 7 (p 0) (p 1) (p 2) (p 3) j (book k).law v) (E+p 2+1+78*24*2^20+1) := by
  let p := population κ
  let m := p 0+p 1
  let val := fun i : Cell => propagate r p (F i.2) (rebuild m i)
  let w := fun i : Cell => if j < i.2 then 0 else
    if i.1.2 = 0 then sweepAt 7 i.1.1 (p 2) (p 3) (j-i.2) v else ⌊val i⌋₊
  have ps : m + p 2 + p 3 = q := by
    have := population_load κ
    rwa [load,Fin.sum_univ_four] at this
  have bound (i : Cell) (h : i ∈ Live.cells m) :
      val i ≤ 2^196 ∧ bracket (val i) (w i) (E+p 2+1) := by
    refine ⟨transfer_le hi _ _ _ _ (transfer_le hi _ _ _ _ (fun t => (ok i.2 t).2)) _,?_⟩
    unfold w
    split
    next ht =>
      have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ ht,zero_mul]
      rw [show val i = 0 by unfold val; rw [eq,propagate_mul,zero_mul]]
      simp only [bracket,Nat.cast_zero,zero_add]
      exact ⟨le_rfl,by positivity⟩
    next ht =>
      split
      next hv =>
        have sz : i.1.1 < m+1 := mem_range.mp (mem_sigma.mp (mem_product.mp h).1).1
        unfold val rebuild
        rw [hv]
        apply sweep_error lo hi
        intro u hu
        exact est _ (le_of_not_gt ht) u (by omega)
      next =>
        have nn : 0 ≤ val i := by
          have nonneg (c : Fin 4) (n) (f : Pop → ℚ) (hh : ∀ u, 0 ≤ f u) (b : Pop) :
              0 ≤ (transfer r c)^[n] f b := by
            induction n generalizing b with
            | zero => exact hh _
            | succ n ih =>
              rw [iterate_succ_apply',transfer]
              exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) (ih _)) (by positivity)
          exact nonneg _ _ _ (nonneg _ _ _ fun u => (ok _ u).1) _
        have fl := floor_bracket _ nn
        exact ⟨fl.1,fl.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩
  have row := fine_step U s hi κ k (E+p 2+1) F w (by omega)
    (by rw [if_neg (by omega)]; exact hm) (drop 79 hj) bound
  dsimp only at row ⊢
  have none (d : ℕ) : w (⟨0,0⟩,d) = 0 := by simp [w,no_sweep nv]
  rw [law r lo hi _ _ ha hm j hj w (by intro i h; exact if_pos h) none] at row
  have eq : dots ((book k).law.getD (ix (p 0) (p 1)) [])
      (fun i d => w (⟨i+1,0⟩,j-d)) j =
      dots ((book k).law.getD (ix (p 0) (p 1)) [])
        (fun i d => sweepAt 7 (i+1) (p 2) (p 3) d v) j := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    simp only [w,show j-(j-d)=d by omega,not_lt.mpr (show d ≤ j by omega),if_false,if_true]
  unfold update
  rw [← eq]
  exact row

theorem middle_error (lo : 2 ≤ r.val) (hi : r.val < 14) (law : MiddleLaw U k s) (nv : NoOwn v)
    (hj : j < 79) (hq : q ≤ 28) (κ : State q) (hv : GridOk 79 v)
    (F : ℕ → Pop → ℚ) (ok : ∀ d p, 0 ≤ F d p ∧ F d p ≤ 2^196)
    (drop : ∀ d > j, ∀ p, F d p = 0)
    (est : ∀ d ≤ j, ∀ p, load p = q → bracket (F d p) (lookup 7 (j-d) v p) E) :
    let p := population κ
    bracket (localStep U s r κ fun x t => x^k * F (fine r p x) t)
      (lookup 7 j (Stripe.step q 7 79 (book k).law v) p) (E+q+1+78*24*2^20+1) := by
  dsimp only
  have ps : population κ 0 + population κ 1 + population κ 2 + population κ 3 = q := by
    have := population_load κ
    rwa [load,Fin.sum_univ_four] at this
  have empty (h : population κ 0 + population κ 1 > 7 ∨ population κ 0 = 0) :
      localStep U s r κ (fun x t => x^k * F (fine r (population κ) x) t) = 0 := by
    have score79 (d : Sample q r) : fine r (population κ) (portion U s r κ d) = 79 := by
      by_cases big : population κ 0 + population κ 1 > 7
      · simp [fine,show r.val ≠ 0 by omega,big]
      have ht : 2 ^ roundL r.val = 8 := by
        simp [roundL,show ¬r.val < 2 by omega,hi]
      have no (a : Slot r) : ¬ accepts U s r κ d a := by
        intro hit
        have := High.opened_all hi (h.resolve_left big) hit
        omega
      have z : portion U s r κ d = 0 := by simp [portion,no,umean]
      simp [fine,z]
    rw [← localStep_eq U s hi]
    simp only [score79,drop 79 hj,mul_zero,umean_const]
  unfold lookup
  split
  next inrange =>
    rw [step_read hq (by omega) hj hv (law_sound (checked k).law _)]
    split
    next active =>
      rw [show q-population κ 0-population κ 1-population κ 2 = population κ 3 by omega]
      have ht := middle_active lo hi law nv hj κ active.1 active.2.1 F ok drop est
      exact ⟨ht.1,ht.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩
    next =>
      rw [empty (by omega)]
      simp [bracket]
      positivity
  next =>
    rw [empty (by omega)]
    simp [bracket]
    positivity

def terminal (U k : ℕ) (s : Bool) :=
  ∀ q, 2 ≤ q → q ≤ 28 → ∀ p, load p = q → ∀ j < 79,
    bracket (suffix U q s k fine (fun _ : Fin 1 => 14) (test j) p)
      (lookup 7 j (mid q k 0) p) 1

def error (q n : ℕ) := 1+n*(q+1+78*24*2^20+1)

/-- The twelve middle steps require just one common law and the terminal
estimate, with no free hypotheses on the intermediate arrays. -/
theorem middle_chain (law : MiddleLaw U k s) (last : terminal U k s)
    (lq : 2 ≤ q) (hq : q ≤ 28) (t : ℕ) (ht : t ≤ 12)
    (rs : Fin (t+1) → Fin 15) (order : ∀ i, (rs i).val + t = 14 + i.val)
    (p : Pop) (hp : load p = q) (hj : j < 79) :
    bracket (suffix U q s k fine rs (test j) p)
      (lookup 7 j (mid q k t) p) (error q t) := by
  induction t generalizing p j with
  | zero =>
    have e : rs = fun _ => 14 := funext fun i => Fin.ext (by
      have := order i
      change (rs i).val = 14
      omega)
    rw [e,show error q 0 = 1 by simp [error]]
    exact last q lq hq p hp j hj
  | succ t ih =>
    obtain ⟨κ,rfl⟩ := realize p hp
    have ord := order 0
    simp only [Fin.val_zero,Nat.add_zero] at ord
    have lo : 2 ≤ (rs 0).val := by omega
    have hi : (rs 0).val < 14 := by omega
    let tail := fun i : Fin (t+1) => rs i.succ
    let F := fun d => suffix U q s k fine tail (fun i => test j (d+i))
    have ok (d u) : 0 ≤ F d u ∧ F d u ≤ 2^196 := by
      apply chain_bounds
      intro i
      unfold test
      split <;> norm_num
    have drop (d) (hd : j < d) (u) : F d u = 0 := by
      have z := chain_bounds U s k (byPop fine) _ tail (representative q u)
        (fun i => test j (d+i)) 0 (fun i => by simp [test,show d+i ≠ j by omega])
      exact le_antisymm z.2 z.1
    have est (d) (hd : d ≤ j) (u) (hu : load u = q) :
        bracket (F d u) (lookup 7 (j-d) (mid q k t) u) (error q t) := by
      have eq : (fun i => test j (d+i)) = test (j-d) := by
        funext i
        simp only [test,show d+i = j ↔ i = j-d by omega]
      unfold F
      rw [eq]
      exact ih (by omega) tail (fun i => by
        have := order i.succ; simp only [Fin.val_succ] at this; unfold tail; omega)
        u hu (by omega)
    rw [suffix_step U s k fine rs hi,show error q (t+1) = error q t + q + 1 + 78*24*2^20 + 1 by
      unfold error; ring]
    exact middle_error lo hi law (no_mid q k t) hj hq κ (iterate_ok (checked k).base t) F ok drop est

set_option maxHeartbeats 240000

def shape (law : Rows) := (List.range 8).all fun a => (List.range (8-a)).all fun b =>
    decide ((law.getD (ix a b) []).length ≤ a+b) && (law.getD (ix a b) []).all (rowCheck 24)

theorem shape_ok (k : ℕ) : shape (book k).law = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | _+2 => change shape Packed.Fine2law = true; decide +kernel

theorem lengths {a b : ℕ} (hm : a+b ≤ 7) (k : ℕ) :
    let xs := (book k).law.getD (ix a b) []
    xs.length ≤ a+b ∧ ∀ i, RowOk 24 (xs.getD i 0) := by
  have t := shape_ok k
  unfold shape at t
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨le,ok⟩ := t a (by omega) b (by omega)
  refine ⟨le,fun i => ?_⟩
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < ((book k).law.getD (ix a b) []).length
  · rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact row_sound (ok _ (List.getElem_mem h))
  · rw [List.getElem?_eq_none (by omega)]
    exact row_zero _

/-- The nonzero child rows have a single index. All entries off that axis
have zero truncated weight. Only 24 digits per row need comparison. -/
def Digits (U k : ℕ) (s : Bool) : Prop :=
  ∀ r : Fin 15, 2 ≤ r.val → r.val < 14 → ∀ a b, 0 < a → a+b ≤ 7 →
    ∀ i t, i+t ≤ a+b → ∀ d < 24, 0 < i+t →
      truncateCoeff (Live.coeff U s r a b k (⟨i,t⟩,d)) =
      if t = 0 then get (((book k).law.getD (ix a b) []).getD (i-1) 0) d else 0

theorem reduce_dots (m j : ℕ) (xs : List ℕ) (c : Cell → ℚ) (f : Cell → ℕ)
    (le : xs.length ≤ m) (ok : ∀ i, RowOk 24 (xs.getD i 0))
    (hd : ∀ i t, i+t ≤ m → ∀ d < 24, 0 < i+t →
      truncateCoeff (c (⟨i,t⟩,d)) =
      if t = 0 then get (xs.getD (i-1) 0) d else 0)
    (skip : ∀ i, j < i.2 → f i = 0) (none : ∀ d, f (⟨0,0⟩,d) = 0) :
    roundedDot (Live.cells m) c f =
      dots xs (fun i d => f (⟨i+1,0⟩,j-d)) j / 2^176 := by
  have eq (i : ℕ) (hi' : i ≤ m) :
      (∑ t ∈ range (m+1-i), ∑ d ∈ range 24,
        truncateCoeff (c (⟨i,t⟩,d)) * f (⟨i,t⟩,d)) =
      ∑ d ∈ range 24, get (xs.getD (i-1) 0) d * f (⟨i,0⟩,d) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · refine sum_congr rfl fun d hd' => ?_
      by_cases z : i = 0
      · simp [z,none]
      rw [hd i 0 (by omega) d (mem_range.mp hd') (by omega),if_pos rfl]
    · intro t ht hn
      have := mem_range.mp ht
      refine sum_eq_zero fun d hd' => ?_
      rw [hd i t (by omega) d (mem_range.mp hd') (by omega),if_neg hn,zero_mul]
  unfold roundedDot dots Live.cells
  rw [sum_product,sum_sigma,sum_congr rfl (fun i h => eq i (Nat.le_of_lt_succ (mem_range.mp h))),
    sum_range_succ']
  simp only [none,mul_zero,sum_const_zero,add_zero,Nat.add_sub_cancel]
  apply congrArg (fun x : ℕ => x / 2^176)
  rw [← sum_subset (range_mono (show xs.length ≤ m from le))]
  · refine sum_congr rfl fun i _ => ?_
    have e (d : ℕ) (t : d < j+1) : j-(j-d)=d := by omega
    rcases le_total 24 (j+1) with h|h
    · rw [← sum_subset (range_mono h) (f := fun d => get (xs.getD i 0) d * f (⟨i+1,0⟩,j-(j-d)))]
      · exact sum_congr rfl fun d h' => by rw [e d (lt_of_lt_of_le (mem_range.mp h') h)]
      · intro d _ hn
        rw [row_tail (ok i) d (le_of_not_gt (mt mem_range.mpr hn)),zero_mul]
    · rw [← sum_subset (range_mono h)]
      · exact sum_congr rfl fun d h' => by rw [e d (mem_range.mp h')]
      · intro d _ hn
        rw [skip _ (show j < d by simp only [mem_range] at hn; omega),mul_zero]
  · intro i _ hn
    simp only [mem_range] at hn
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hn)]

theorem of_digits {U k : ℕ} {s : Bool} (hd : Digits U k s) : MiddleLaw U k s := by
  intro r lo hi a b ha hm j _ f skip none
  let xs := (book k).law.getD (ix a b) []
  obtain ⟨le,ok⟩ := lengths hm k
  exact reduce_dots (a+b) j xs _ f le ok (hd r lo hi a b ha hm) skip none

end
end Pair54.Row.Live.Radix
