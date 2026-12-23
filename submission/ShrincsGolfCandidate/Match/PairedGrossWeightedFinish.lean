import ShrincsGolfCandidate.Match.PairedGrossWeightedRoots
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Single-index kernels for sums and ranges of finite checks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed

-- `Bool.rec` in place of `cond` in `prefixMax` below: one kernel unfolding per step instead of four.
-- The lemma is not a `rfl` lemma. (`all` keeps its `and`: later files use its unfolded form.)
theorem condRec {α : Type} (c : Bool) (x y : α) : Bool.rec (motive := fun _ => α) y x c = cond c x y := by
  cases c <;> rfl

def roll (n : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z => Nat.add z (f i)) n

def all (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i z => and z (f i)) n

def prefixMax (n : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z =>
    Bool.rec (motive := fun _ => ℕ) z (f i) (Nat.ble z (f i))) n

variable {n i d : ℕ} {f : ℕ → ℕ} {p : ℕ → Bool} {g : ℕ → ℚ}

theorem roll_eq (n : ℕ) (f : ℕ → ℕ) : roll n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [roll]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem upper_roll (h : ∀ i < n, g i ≤ val d (f i)) :
    ∑ i ∈ range n, g i ≤ val d (roll n f) := by
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq ?_
  simp only [roll_eq,val,Nat.cast_sum,Finset.sum_div]

theorem same_roll (h : ∀ i < n, g i = val d (f i)) :
    ∑ i ∈ range n, g i = val d (roll n f) := by
  refine (sum_congr rfl (fun i hi => h i (mem_range.mp hi))).trans ?_
  simp only [roll_eq,val,Nat.cast_sum,Finset.sum_div]

theorem all_true (h : all n p = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (all n p && p n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hr
    exact ih hl e

theorem le_max (hi : i < n) : f i ≤ prefixMax n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ Bool.rec (motive := fun _ => ℕ) (prefixMax n f) (f n) (Nat.ble (prefixMax n f) (f n))
    rw [condRec]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · by_cases h : prefixMax i f ≤ f i
      · rw [Nat.ble_eq.mpr h]; exact le_rfl
      have hh : Nat.ble (prefixMax i f) (f i) = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
      rw [hh]
      exact le_of_not_ge h
    specialize ih e
    cases h : Nat.ble (prefixMax n f) (f n) <;> simp_all [Nat.ble_eq]
    omega

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Exact integer binomial averages on the three count axes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
open Pair54.Row.Live.High.Cache.Paired (binomial)

def urn (a : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) f
    (fun _ g i => Nat.add (Nat.mul a (g i)) (g (Nat.add i 1)))

variable {n d : ℕ} {f : ℕ → ℕ} {g : ℕ → ℚ}

theorem bin_eq (n d : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    bin n (fun i => val d (f (k+i))) = val (8^n*d) (urn 7 f n k) := by
  induction n generalizing k with
  | zero => simp [bin,urn]
  | succ n ih =>
    rw [bin]
    have E (i : ℕ) : k+(i+1) = k+1+i := by omega
    rw [show (fun i => val d (f (k+(i+1)))) = (fun i => val d (f (k+1+i))) by
      funext i; rw [E],ih,ih]
    change (7 * val (8^n*d) (urn 7 f n k) + val (8^n*d) (urn 7 f n (k+1))) / 8 =
      val (8^(n+1)*d) (7*urn 7 f n k + urn 7 f n (k+1))
    simp [val, pow_succ]
    ring

theorem bin_bound (n d : ℕ) (f : ℕ → ℕ) (h : ∀ i ≤ n, g i ≤ val d (f i)) :
    bin n g ≤ val (8^n*d) (urn 7 f n 0) := by
  rw [← bin_eq]
  simpa only [zero_add] using bin_mono n h

theorem bin_price (n d : ℕ) (f : ℕ → ℕ) (h : ∀ i ≤ n, g i ≤ val d (f i)) :
    bin n g ≤ val d (crop (8^n) (urn 7 f n 0)) :=
  (bin_bound n d f h).trans (rounded (by positivity) _ _)

theorem fair_eq (n d : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    binomial (fun i => val d (f i)) n k = val (2^n*d) (urn 1 f n k) := by
  induction n generalizing k with
  | zero => simp [binomial,urn]
  | succ n ih =>
    change (binomial _ n k + binomial _ n (k+1))/2 =
      val (2^(n+1)*d) (1*urn 1 f n k + urn 1 f n (k+1))
    rw [ih,ih]
    simp [val,pow_succ]
    ring

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the five already certified local books for both draws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
open Pair54.Row.Live.High.Cache
open Pair54.Row.Live.High.Cache.Paired

noncomputable def rates (rear : Bool) (e f : ℕ) : List (List ℕ) :=
  if f = 0 then
    if e = 8 then (if rear then rearA else frontA)
    else (if rear then rearB else frontB)
  else if e = 8 ∧ f = 8 then (if rear then rearAA else frontAA)
  else if e = 9 ∧ f = 9 then (if rear then rearBB else frontBB)
  else (if rear then rearAB else frontAB)

noncomputable def front (e f a b i j : ℕ) :=
  cell 0 (a+b) (entry (rates false e f) (a+b) a) i j

noncomputable def rear (e f a b z i : ℕ) :=
  cell 2 (a+b+z) (entry (rates true e f) (a+b+z) (slot (a+b+z) a b)) i 0

def den : ℕ := 2^176

variable {e f a b z i j : ℕ}

theorem fp (h : frontOK e f (rates false e f) = true) (hm : a+b ≤ 12) (hi : i+j ≤ a+b) :
    frontProb e f a b i j ≤ val den (front e f a b i j) := by
  have H := frontEq h hm hi
  rw [front,← H]
  unfold val den
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact probability_le _ _ _ _ (by unfold denom; positivity)

theorem rp (h : rearOK e f (rates true e f) = true) (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) :
    rearProb e f a b z i ≤ val den (rear e f a b z i) := by
  have H := rearEq h hm hi
  rw [rear,← H]
  unfold val den
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact probability_le _ _ _ _ (by unfold denom; positivity)

theorem front_rate (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+b ≤ 12) (hi : i+j ≤ a+b) :
    frontProb e f a b i j ≤ val den (front e f a b i j) := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl|rfl
  · exact fp okA1 hm hi
  · exact fp okAA1 hm hi
  · exact fp okAB1 hm hi
  · exact fp okB1 hm hi
  · rw [frontProb,poly_swap (by decide : 9 ≠ 0) (by decide : 8 ≠ 0)]
    exact fp (e := 8) (f := 9) okAB1 hm hi
  · exact fp okBB1 hm hi

theorem rear_rate (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) :
    rearProb e f a b z i ≤ val den (rear e f a b z i) := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl|rfl
  · exact rp okA2 hm hi
  · exact rp okAA2 hm hi
  · exact rp okAB2 hm hi
  · exact rp okB2 hm hi
  · rw [rearProb,show opposite 9 = 8 by rfl,show opposite 8 = 9 by rfl,
      poly_swap (by decide : 8 ≠ 0) (by decide : 9 ≠ 0)]
    exact rp (e := 8) (f := 9) okAB2 hm hi
  · exact rp okBB2 hm hi

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Integer linear charges for the retained counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
open Pair54.Row.Live.High.Cache.Paired
  (frontProb rearProb probability binomial)

def rate (r : Bool) (e f x a b : ℕ) (g : Prefix → ℚ) :=
  if a = 0 ∧ b < 8 then 0
  else if r then
    if a+b ≤ 12 then ∑ i ∈ range (a+b+1), rearProb e f x (a-x) b i * g ⟨i,0⟩
    else bin (a+b) fun i => g ⟨i,0⟩
  else
    if a+b ≤ 12 then ∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
      frontProb e f a b i j * g ⟨i+j,i⟩
    else bin (a+b) fun i => binomial (fun j => g ⟨i,j⟩) i 0

def Covered (n d : ℕ) (g : Prefix → ℚ) (u : ℕ → ℕ → ℕ) :=
  ∀ i j, j ≤ i → i ≤ n → g ⟨i,j⟩ ≤ val d (u i j)

theorem bound_fair (n d i : ℕ) (g : ℕ → ℚ) (u : ℕ → ℕ)
    (h : ∀ j ≤ n, g (i+j) ≤ val d (u (i+j))) :
    binomial g n i ≤ val (2^n*d) (urn 1 u n i) := by
  rw [← fair_eq]
  induction n generalizing i with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    let f := fun j => val d (u j)
    change (binomial g n i + binomial g n (i+1))/2 ≤
      (binomial f n i + binomial f n (i+1))/2
    refine div_le_div_of_nonneg_right (add_le_add (ih _ (fun j hj => h j (by omega)))
      (ih _ ?_)) (by norm_num)
    intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    exact h _ (by omega)

theorem prob_nn (h d a i j : ℕ) : 0 ≤ probability h d a i j := by
  unfold probability
  split <;> positivity

variable {e f x a b d : ℕ} {u : ℕ → ℕ → ℕ} {g : Prefix → ℚ}

theorem bill_rear (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hx : x ≤ a) (hm : a+b ≤ 12) (H : Covered (a+b) d g u) :
    ∑ i ∈ range (a+b+1), rearProb e f x (a-x) b i * g ⟨i,0⟩ ≤
      val (den*d) (roll (a+b+1) fun i => rear e f x (a-x) b i * u i 0) := by
  refine upper_roll fun i hi => ?_
  rw [← mul]
  exact (mul_le_mul_of_nonneg_left (H _ _ (by omega) (by omega)) (prob_nn _ _ _ _ _)).trans
    (mul_le_mul_of_nonneg_right (rear_rate he hf (by omega) (by omega)) (nn _ _))

theorem bill_front (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+b ≤ 12) (H : Covered (a+b) d g u) :
    ∑ i ∈ range (a+b+1), ∑ j ∈ range (a+b+1-i),
        frontProb e f a b i j * g ⟨i+j,i⟩ ≤
      val (den*d) (roll (a+b+1) fun i => roll (a+b+1-i) fun j =>
        front e f a b i j * u (i+j) i) := by
  refine upper_roll fun i hi => upper_roll fun j hj => ?_
  rw [← mul]
  exact (mul_le_mul_of_nonneg_left (H _ _ (by omega) (by omega)) (prob_nn _ _ _ _ _)).trans
    (mul_le_mul_of_nonneg_right (front_rate he hf hm (by omega)) (nn _ _))

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply a checked local price and the free count law above the cutoff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 320000
attribute [local instance 10] Classical.propDecidable

namespace Fixed

def freeCash (r : Bool) (n : ℕ) (u : ℕ → ℕ → ℕ) :=
  crop (8^n) (urn 7 (fun i =>
    if r then u i 0 else crop (2^i) (urn 1 (u i) i 0)) n 0)

noncomputable def priced (r : Bool) (e f x a b : ℕ) (u : ℕ → ℕ → ℕ) :=
  if a = 0 ∧ b < 8 then 0
  else if a+b ≤ 12 then
    crop den (if r then roll (a+b+1) fun i => rear e f x (a-x) b i * u i 0
      else roll (a+b+1) fun i => roll (a+b+1-i) fun j => front e f a b i j * u (i+j) i)
  else freeCash r (a+b) u

variable {e f x a b d : ℕ} {u : ℕ → ℕ → ℕ} {g : Prefix → ℚ}

theorem cost_rate (r : Bool) (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hx : x ≤ a) (H : Covered (a+b) d g u) :
    rate r e f x a b g ≤ val d (priced r e f x a b u) := by
  rw [rate,priced]
  by_cases h : a = 0 ∧ b < 8
  · rw [if_pos h,if_pos h,zero]
  rw [if_neg h,if_neg h]
  have hp : 0 < den := by decide
  cases r <;> by_cases hm : a+b ≤ 12 <;>
    simp only [hm,freeCash,Bool.false_eq_true,if_false,if_true]
  · exact (bill_front he hf hm H).trans (rounded hp _ _)
  · refine bin_price _ d (fun i => crop (2^i) (urn 1 (u i) i 0)) (fun i hi => ?_)
    have E := bound_fair i d 0 (fun j => g ⟨i,j⟩) (u i) (fun j hj => by
      simpa only [zero_add] using H i j hj hi)
    exact E.trans (rounded (k := 2^i) (by positivity) d _)
  · exact (bill_rear he hf hx hm H).trans (rounded hp _ _)
  · exact bin_price _ d (fun i => u i 0) (fun i hi => H i 0 (Nat.zero_le i) hi)

theorem one_rate (r : Bool) (s : Fin 2) (hx : x ≤ a) (H : Covered (a+b) d g u) :
    cash r s x a b g ≤ val d (priced r (energy s false) 0 x a b u) :=
  cost_rate r (order_range s false) (.inl rfl) hx H

theorem two_rate (r : Bool) (s t : Fin 2) (hx : x ≤ a) (H : Covered (a+b) d g u) :
    cashBoth r s t x a b g ≤ val d (priced r (energy s false) (energy t false) x a b u) :=
  cost_rate r (order_range s false) (.inr (order_range t false)) hx H

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute weighted local upper values with two passive binomial means.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Fixed
open Pair54.Row.Live (population)
open Pair54.Row.Live.High.Up (Table units)

abbrev Numbers := ℕ → Table

def scale : ℕ := 2^248

def lookup (v : Numbers) : Factor :=
  fun k i j => Fixed.val scale (v k.size k.first i j)

def sample (v : Numbers) (c d u x : ℕ) :=
  crop (8^c) (urn 7 (fun i =>
    crop (8^d) (urn 7 (fun j => crop u (v u x i j)) d 0)) c 0)

noncomputable def piece (r : Bool) (e q : ℕ) (v : Numbers)
    (a x b c : ℕ) :=
  (a+b)*priced r e e x a b (sample v c (q-(a+b+c)))

theorem per_cap (u n : ℕ) : fee u (Fixed.val scale n) ≤ Fixed.val scale (crop u n) := by
  by_cases h : u = 0
  · rw [h,fee,Nat.cast_zero,div_zero]
    exact Fixed.nn _ _
  have E : fee u (Fixed.val scale n) = Fixed.val (u*scale) n := by
    simp [fee,Fixed.val,div_eq_mul_inv]; ring
  rw [E]
  exact rounded (by omega) _ _

variable {q : ℕ}

theorem sample_cap (v : Numbers) (a : Marks q) (u x : ℕ) :
    passive (share (lookup v)) a ⟨u,x⟩ ≤ Fixed.val scale
      (sample v (population a 2) (population a 3) u x) := by
  refine bin_price _ _ _ (fun i _ => bin_price _ _ _ (fun j _ => ?_))
  exact per_cap _ _

theorem piece_cap (r : Bool) (s : Fin 2) (o : Bits q)
    (v : Numbers) (a : Marks q) :
    pay r s o a (lookup v) ≤ Fixed.val scale
      (piece r (energy s false) q v (population a 0) (count8 o a)
        (population a 1) (population a 2)) := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have D := Live.High.Cache.Paired.two_cards a o true
  have H : count8 o a ≤ population a 0 := by unfold count8; omega
  rw [pay,piece,← Fixed.scale,active_size,show q - (population a 0 +
    population a 1 + population a 2) = population a 3 by omega]
  exact mul_le_mul_of_nonneg_left (Fixed.two_rate r s s H (fun i j _ _ => sample_cap _ _ i j))
    (by positivity)

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Terminal values from the existing endpoint inequality.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
open Pair54.Row.Live.High

def end1 (n : ℕ) := crop (2^88) (Local.last 1 n 0 0)
def end2 (n : ℕ) := 2^72 * Local.last 2 n 0 0

theorem last_rate (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    finishRate k n ≤ val (2^248) (Local.last k n 0 0) := by
  have H := Local.last_ok hk ![n,0,0,0]
  change finishRate k n ≤ (Local.last k n 0 0 : ℚ) / 2^248 at H
  simpa only [val,Nat.cast_pow,Nat.cast_ofNat] using H

theorem bounds (q : ℕ) : Begins q (fun i => val two (end2 i)) (fun i => val one (end1 i)) := by
  constructor
  · intro i
    exact nn _ _
  · intro i
    exact nn _ _
  · intro i _
    refine (last_rate _ 1 (.inl rfl)).trans ?_
    exact rounded (k := 2^88) (by decide) one (Local.last 1 i 0 0)
  · intro i _
    refine (last_rate _ 2 (.inr rfl)).trans_eq ?_
    exact (reduce (k := 2^72) (d := 2^248) (by decide)).symm

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Tabulate each weighted block, retaining the chosen order on its second draw.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (population)
open Pair54.Row.Live.High.Up (Table)

def wrap (v : Table) : Numbers := fun a _ b c => if a = 0 then 0 else v a b c

noncomputable def rear (q : ℕ) (v : Table) (s : Fin 2) : Numbers :=
  fun a x b c => if a = 0 then 0 else piece true (energy s false) q (wrap v) a x b c

noncomputable def front (q : ℕ) (v : Table) : Table := fun a b c =>
  Fixed.crop 2 (piece false 8 q (rear q v 0) a 0 b c + piece false 9 q (rear q v 1) a 0 b c)

variable {q : ℕ}

theorem piece_empty (r : Bool) (e q : ℕ) (v : Numbers) (x b c : ℕ)
    (h : b < 8) : piece r e q v 0 x b c = 0 := by
  simp only [piece,Fixed.priced,h,true_and,if_true,mul_zero]

theorem plain (e q : ℕ) (v : Numbers) (a x b c : ℕ) :
    piece false e q v a x b c = piece false e q v a 0 b c := by
  simp only [piece,Fixed.priced,Bool.false_eq_true,if_false]

theorem average_cap (x y : ℕ) :
    (Fixed.val scale x + Fixed.val scale y) / 2 ≤ Fixed.val scale (Fixed.crop 2 (x+y)) := by
  rw [← Fixed.add]
  have E := per_cap 2 (x+y)
  simpa only [fee,Nat.cast_ofNat] using E

theorem wrap_good (v : Table) : Good (lookup (wrap v)) where
  nn := fun _ _ _ => Fixed.nn _ _
  empty := by
    intro k i j h
    simp [lookup,wrap,h,Fixed.zero]

theorem rear_good (v : Table) (s : Fin 2) : Good (lookup (rear q v s)) where
  nn := fun _ _ _ => Fixed.nn _ _
  empty := by
    intro k i j h
    simp [lookup,rear,h,Fixed.zero]

theorem finite_block (hq : q < 8) (v : Table) :
    Block q (lookup (wrap v)) (fun s => lookup (rear q v s))
      (lookup (wrap (front q v))) := by
  refine ⟨wrap_good _, rear_good _, ?_, ?_⟩
  · intro s o a
    refine (piece_cap true s o (wrap v) a).trans_eq ?_
    have H := (valid_here a o).1
    have B : population a 1 < 8 := by omega
    simp only [cost,readAt,lookup,rear,Bool.false_eq_true,if_false]
    split
    next h => rw [h,piece_empty _ _ _ _ _ _ _ B]
    rfl
  · intro o a
    have E (s : Fin 2) := (piece_cap false s (fun _ => 0) (rear q v s) a).trans_eq
      (congrArg (Fixed.val scale) (plain _ _ _ _ _ _ _))
    refine (div_le_div_of_nonneg_right (add_le_add (E 0) (E 1)) (by norm_num)).trans ?_
    refine (average_cap _ _).trans_eq ?_
    have H := (valid_here a o).1
    have B : population a 1 < 8 := by omega
    simp only [cost,readAt,lookup,wrap,if_true]
    split
    next h =>
      rw [h,piece_empty _ _ _ _ _ _ _ B,piece_empty _ _ _ _ _ _ _ B]
      rfl
    rfl

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A single integer recurrence witnesses the weighted six-block inequality.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (population Pop)
open Pair54.Row.Live.High.Up (Table)

noncomputable def stages (q : ℕ) :=
  Nat.rec (motive := fun _ => Table) (Live.High.Local.last 2) (fun _ x => front q x)

def read (v : Table) (p : Pop) :=
  Fixed.val scale (if p 0 = 0 then 0 else v (p 0) (p 1) (p 2))

theorem clean_read (v : Table) : clean (read v) := by
  refine ⟨fun _ => Fixed.nn _ _, fun p h => ?_⟩
  simp [read,h,Fixed.zero]

variable {q U : ℕ}

theorem stage_zero (U : ℕ) (R : Fin 0 → ℕ) : Stands q U R (lookup (wrap (Live.High.Local.last 2))) := by
  intro s o a
  have E : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
  rw [walk,end_eq _ _ _ E,if_false,if_pos rfl]
  refine (Fixed.last_rate (population a 0) 2 (.inr rfl)).trans_eq ?_
  simp only [cost,readAt,lookup,wrap,if_true]
  split
  next h => rw [h]; rfl
  rfl

theorem stages_hold (hq : q < 8) (U : ℕ) :
    ∀ n (R : Fin n → ℕ), (∀ i, 2 ≤ R i) → Stands q U R (lookup (wrap (stages q n)))
  | 0,R,_ => stage_zero U R
  | n+1,R,hr => (finite_block hq (stages q n)).next R
    (stages_hold hq U n (fun i => R i.succ) (fun i => hr i.succ)) (hr _)

theorem final_stage (hq : q < 8) (U : ℕ) (s : Bool) (a : Marks q) :
    walk U s s 6 start a a False ≤ read (stages q 6) (population a) :=
  stages_hold hq U 6 start (fun i => by unfold start; omega) s (fun _ => 0) a

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reuse both opening tables on the weighted single-path upper.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (Pop load)
open Pair54.Row.Live.High
open Pair54.Row.Live.High.Up (Table)

def net (v : Table) : Table := fun a b c =>
  if a = 0 then 0 else Fixed.crop a (v a b c)

def widen (v : Table) : Table := fun a b c => (a+b)*v a b c

variable {q U : ℕ} {r : Fin 15} {s : Bool}

theorem per_read (v : Table) (p : Pop) :
    per (read v) p ≤ Up.read (net v) p := by
  by_cases h : p 0 = 0
  · simp [per,fee,h,Up.read,net,Up.units]
  simp only [per,read,Up.read,net,h,if_false]
  simpa only [Up.units,Fixed.val,scale,Nat.cast_pow,Nat.cast_ofNat] using
    per_cap (p 0) (v (p 0) (p 1) (p 2))

theorem open_read (hr : r.val < 14) (hq : q < 8) (v : Table) (p : Pop) (hp : load p = q) :
    opening U s r (read v) p ≤ read (widen (Local.row U q 2 s r (net v))) p := by
  rw [opening,read]
  split
  next h =>
    have H : p 1 < 2 ^ roundL r.val := by
      rw [load,Fin.sum_univ_four] at hp
      have W : 8 ≤ 2 ^ roundL r.val := by
        unfold roundL
        split_ifs <;> decide
      omega
    rw [empty hr (by decide : 2 ≠ 0) h H,mul_zero,Fixed.zero]
  next =>
    have B := (mono (U := U) (s := s) (k := 2) hr hp
      (fun p _ => per_read v p)).trans (Local.row_ok hr (.inr rfl) p hp (net v))
    refine (mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ ((p 0+p 1 : ℕ) : ℚ))).trans_eq ?_
    simp only [widen,Fixed.val,scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      Up.read,Up.units,mul_div_assoc]

noncomputable def lower (U q : ℕ) (s : Bool) (v : Table) :=
  widen (Cache.advance q 1 (Cache.grid U 2 s) (net v))

noncomputable def upper (q : ℕ) (v : Table) :=
  widen (Cache.advance q 0 Cache.start2 (net v))

theorem lower_eq (U q : ℕ) (s : Bool) (v : Table) :
    lower U q s v = widen (Local.row U q 2 s 1 (net v)) := by
  have E : Cache.matchesRow (Cache.grid U 2 s) (if U = 16 then 16 else 64) 2
      (if U = 16 then s else false) 1 = true := by
    by_cases h : U = 16
    · simp only [Cache.grid,h,if_true]
      cases s
      exacts [Cache.raw2_ok,Cache.syn2_ok]
    · simp only [Cache.grid,h,if_false]
      exact Cache.broad2_ok
  rw [lower, Cache.advance_eq (by decide : (1 : Fin 15).val < 14) E]
  by_cases h : U = 16
  · simp only [h,if_true]
  · simp only [h,if_false]
    rw [Local.row_eq (V := U) (t := s) (r := 1) (.inr ⟨by decide,h⟩)]

theorem upper_eq (U q : ℕ) (s : Bool) (v : Table) :
    upper q v = widen (Local.row U q 2 s 0 (net v)) := by
  rw [upper, Cache.advance_eq (by decide : (0 : Fin 15).val < 14) Cache.start2_ok,
    Local.row_eq (V := U) (t := s) (r := 0) (.inl rfl)]

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A scalar gross certificate at loads below eight.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Weighted
open Pair54.Row.Live (weights seed population population_load)
open Pair54.Row.Live.High
open Pair54.Row.Live.High.Up (Table)

noncomputable def arriveAt (U q : ℕ) (s : Bool) :=
  upper q (lower U q s (stages q 6))

noncomputable def line (U q : ℕ) (s : Bool) :=
  Cache.roll (weights U) 64 (net (arriveAt U q s)) q 0 0 0

noncomputable def gross (U q : ℕ) :=
  q * (3 * line U q true + 5 * line U q false)

variable {q U : ℕ}

theorem face_upper (hq : q < 8) (U : ℕ) (s : Bool) (a : Marks q) :
    heads U s s a a False ≤ read (arriveAt U q s) (population a) := by
  let f := fun t => read (lower U q t (stages q 6))
  have L (t : Bool) (b : Marks q) : leaves U t t b b False ≤ f t (population b) := by
    unfold f
    rw [lower_eq]
    exact (leaves_price (clean_read _) (final_stage hq U) t b).trans
      (open_read (by decide : (1 : Fin 15).val < 14) hq _ _ (population_load b))
  rw [arriveAt,upper_eq U q s]
  exact (heads_price (f := f) (fun _ => clean_read _) L s a).trans
    (open_read (by decide : (0 : Fin 15).val < 14) hq _ _ (population_load a))

theorem line_upper (U q : ℕ) (s : Bool) :
    seed U (per (read (arriveAt U q s))) q 0 ≤ Up.units (line U q s) := by
  rw [line,Cache.roll_eq]
  exact (Cache.Paired.seed_le (q := q) (fun p _ => per_read _ p) _ _
    (by simp [Live.load])).trans (Up.start_ok U _ _ _)

theorem final [NeZero U] (hu : Pair54.Lane.Route U) (hq : q < 8)
    {w : ℕ} (h : gross U q ≤ w * 2^55) :
    products U q ≤ (w : ℚ) / 2^196 := by
  refine (root_price hu (f := fun s => read (arriveAt U q s))
    (fun s => clean_read _) (face_upper hq U)).trans ?_
  unfold rootCost
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (line_upper U q true) (by norm_num : (0:ℚ) ≤ 3))
      (mul_le_mul_of_nonneg_left (line_upper U q false) (by norm_num : (0:ℚ) ≤ 5)))
    (by norm_num : (0:ℚ) ≤ 8)) (by positivity : 0 ≤ (q:ℚ))).trans ?_
  have E : (gross U q : ℚ) ≤ (w:ℚ)*2^55 := by exact_mod_cast h
  have P := div_le_div_of_nonneg_right E (by positivity : (0:ℚ) ≤ 2^251)
  unfold gross at P
  push_cast at P
  unfold Up.units
  linarith only [P]

end Weighted

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
